import Q4.Candidate.DecisionVerifierWordResources
import Q4.Candidate.BinaryWordCanonical

/-!
All-input encoding and final polynomial-verifier interface.  The witness bound
and the polynomial Boolean/list transition bound are proved for the single
closed verifier program.  `Code` has a finite first-order syntax with no oracle
or arbitrary-function constructors.  Unbounded arithmetic in its interpreter
uses the concrete Boolean-word routines of BinaryWordArithmetic.

This is not named a mathlib TM2 NP-membership theorem: a generic compilation of
these Boolean/list recursive programs to a selected Turing/register machine,
including its simulation bound and stream serialization, is not proved here.
-/
namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate Q4.Candidate.DecisionVerifier Q4.Candidate.ConvexSeparation

def encodeWordRat (q : ℚ) : WordRat :=
  ⟨BinaryWordArithmetic.encodeInt q.num,q.den.bits⟩

def encodeWordPoint (p : Point) : WordPoint := (encodeWordRat p.1,encodeWordRat p.2)

def encodeWords (x : Input) : WordInput :=
  ⟨x.points.map encodeWordPoint,BinaryWordArithmetic.encodeInt x.threshold⟩

theorem encodeWordRat_raw (q : ℚ) : (encodeWordRat q).raw=(q.num,q.den) := by
  simp [encodeWordRat,WordRat.raw,BinaryWordArithmetic.encodeInt_decode,BinaryWordArithmetic.value_bits]

theorem encodeWordPoint_raw (p : Point) :
    (encodeWordPoint p).raw=((p.1.num,p.1.den),(p.2.num,p.2.den)) := by
  simp [encodeWordPoint,WordPoint.raw,encodeWordRat_raw]

theorem encodeWords_raw (x : Input) : (encodeWords x).raw=encodeRaw x := by
  simp [encodeWords,WordInput.raw,encodeRaw,List.map_map,Function.comp_def,
    encodeWordPoint_raw,BinaryWordArithmetic.encodeInt_decode]

theorem encodeWords_decode (x : Input) : (encodeWords x).raw.decode=x := by
  rw [encodeWords_raw,encodeRaw_decode]

theorem encodeWords_valid (x : Input) : (encodeWords x).raw.Valid := by
  rw [encodeWords_raw]
  exact encodeRaw_valid x

theorem encodeWordPoint_bits (p : Point) : (encodeWordPoint p).bits=pointBits p+3 := by
  simp only [encodeWordPoint,WordPoint.bits,WordRat.bits,encodeWordRat,
    BinaryWordArithmetic.encodeInt_width,←Nat.size_eq_bits_len,pointBits]
  omega

theorem encodeWords_bits (x : Input) :
    (encodeWords x).bits=inputBits x+3*x.points.length+14 := by
  simp [encodeWords,WordInput.bits,BinaryWordArithmetic.encodeInt_width,List.map_map,
    Function.comp_def,encodeWordPoint_bits,List.sum_map_add,inputBits]
  ring

theorem encodeWords_bits_polynomial (x : Input) :
    (encodeWords x).bits ≤ 16*(inputBits x+1) := by
  rw [encodeWords_bits]
  have h := vertices_le_inputBits x
  omega

theorem word_vertices_le_bits (x : WordInput) : x.raw.decode.points.length ≤ x.bits := by
  simpa [WordInput.raw,RawInput.decode] using x.length_le_bits

theorem accepted_word_certificate_size (x : WordInput) (c : Certificate)
    (h : (wordVerifier x c).value=true) :
    certificateEncodingBits c ≤ (x.bits+1)^2 := by
  obtain ⟨_,hv⟩ := (wordVerifier_correct x c).mp h
  have hs := ((verify_correct x.raw.decode c).mp hv).1
  have hbits := certificateBits_of_shape hs
  have hlen : c.length=x.raw.decode.points.length := by
    simpa [certificateShape] using (Bool.and_eq_true_iff.mp hs).1
  unfold certificateEncodingBits
  rw [hbits,hlen]
  have hn := word_vertices_le_bits x
  nlinarith [Nat.mul_self_le_mul_self hn]

/-- The target language on explicit bit-word encodings.  Every denominator
must be positive; repeated points/collinear triples are rejected by the verifier. -/
def Q4WordLanguage (x : WordInput) : Prop :=
  x.raw.Valid ∧ Legal (coordinates x.raw.decode) ∧
    ∃chi : CompleteDrawing.Inner x.raw.decode.points.length → Bool,
      CompleteInput.plainEnergy (coordinates x.raw.decode) chi ≤ (x.raw.decode.threshold:ℝ)

theorem bounded_word_witness (x : WordInput) :
    Q4WordLanguage x ↔ ∃c : Certificate,
      certificateEncodingBits c ≤ (x.bits+1)^2 ∧ (wordVerifier x c).value=true := by
  unfold Q4WordLanguage
  rw [←wordVerifier_accepts_iff]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,accepted_word_certificate_size x c hc,hc⟩
  · rintro ⟨c,_,hc⟩
    exact ⟨c,hc⟩

/-- This implication covers every original finite rational input, including
arbitrary signed thresholds.  It does not restrict the input to a reduction image. -/
theorem original_input_word_witness (x : Input) :
    (Legal (coordinates x) ∧ ∃chi : CompleteDrawing.Inner x.points.length → Bool,
      CompleteInput.plainEnergy (coordinates x) chi ≤ (x.threshold:ℝ)) ↔
    ∃c : Certificate, certificateEncodingBits c ≤ ((encodeWords x).bits+1)^2 ∧
      (wordVerifier (encodeWords x) c).value=true := by
  rw [←bounded_word_witness]
  unfold Q4WordLanguage
  rw [encodeWords_decode]
  simp only [encodeWords_valid,true_and]

/-- For bounded witnesses the complete transition count is a polynomial in
the encoded input alone.  Degree 16 is deliberately loose. -/
theorem bounded_word_runtime (x : WordInput) (c : Certificate)
    (hc : certificateEncodingBits c ≤ (x.bits+1)^2) :
    (wordVerifier x c).steps ≤ (256*verifierTimeConstant)*(x.bits+1)^16 := by
  have h := wordVerifier_steps x c
  have hs : x.bits+certificateEncodingBits c+1 ≤ 2*(x.bits+1)^2 := by nlinarith
  apply h.trans
  calc
    _ ≤ verifierTimeConstant*(2*(x.bits+1)^2)^8 := by gcongr
    _ = _ := by ring

/-- The complete checked verifier interface: exact language recognition,
quadratic witness length, polynomial runtime on every bounded certificate, and
an unconditional polynomial bound on all (also malformed) certificates. -/
theorem q4_closed_word_verifier :
    (∀x, Q4WordLanguage x ↔ ∃c : Certificate,
      certificateEncodingBits c ≤ (x.bits+1)^2 ∧ (wordVerifier x c).value=true) ∧
    (∀x c, certificateEncodingBits c ≤ (x.bits+1)^2 →
      (wordVerifier x c).steps ≤ (256*verifierTimeConstant)*(x.bits+1)^16) ∧
    (∀x c, (wordVerifier x c).steps ≤
      verifierTimeConstant*(x.bits+certificateEncodingBits c+1)^8) :=
  ⟨bounded_word_witness,bounded_word_runtime,wordVerifier_steps⟩

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.encodeWords_decode
#print axioms Q4.Candidate.DecisionVerifier.Program.encodeWords_bits_polynomial
#print axioms Q4.Candidate.DecisionVerifier.Program.accepted_word_certificate_size
#print axioms Q4.Candidate.DecisionVerifier.Program.original_input_word_witness
#print axioms Q4.Candidate.DecisionVerifier.Program.bounded_word_runtime
#print axioms Q4.Candidate.DecisionVerifier.Program.q4_closed_word_verifier
