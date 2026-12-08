import Q4.Candidate.DecisionVerifierWordChecker

/-! Polynomial bounds for the complete Boolean-word interpreter, including
malformed certificates, all coordinate reads, unary loop comparisons, explicit
counter lists, and final binary threshold arithmetic.  Costs are the concrete
recursive Boolean/list transition counters, not a free runtime field attached
to an arbitrary function. -/
namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate Q4.Candidate.DecisionVerifier

private theorem allList_weighted {α : Type*} (f : α → Run Bool) (w : α → ℕ)
    (C D : ℕ) (xs : List α) (h : ∀a∈xs,(f a).steps ≤ C*w a+D) :
    (allListRun f xs).steps ≤ C*(xs.map w).sum+(D+1)*xs.length+1 := by
  induction xs with
  | nil => simp [allListRun]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [allListRun,List.map_cons,List.sum_cons,List.length_cons]
    nlinarith

theorem shapeWordRun_steps (N : ℕ) (c : Certificate) :
    (shapeWordRun N c).steps ≤ 10*(N+certificateEncodingBits c+1)^2 := by
  let f := fun row : List Bool =>
    (⟨(unaryCompare row.length N).value.2,row.length+1+(unaryCompare row.length N).steps+1⟩ : Run Bool)
  have hf (row : List Bool) : (f row).steps ≤ 2*row.length+N+3 := by
    have h := unaryCompare_steps row.length N
    simp only [f]
    omega
  have hr := allList_weighted f List.length 2 (N+3) c (fun row _ => hf row)
  have hc := unaryCompare_steps c.length N
  simp only [shapeWordRun,lengthRun_value,lengthRun_steps]
  change c.length+1+(unaryCompare c.length N).steps+(allListRun f c).steps+1 ≤ _
  let M := N+(c.map List.length).sum+c.length+2
  have hN : N≤M := by dsimp [M]; omega
  have hL : c.length≤M := by dsimp [M]; omega
  have hC : (c.map List.length).sum≤M := by dsimp [M]; omega
  have hM : 2≤M := by dsimp [M]; omega
  have hprod : (N+4)*c.length≤(M+4)*M := Nat.mul_le_mul (by omega) hL
  have hbound : c.length+1+(unaryCompare c.length N).steps+(allListRun f c).steps+1≤10*M^2 := by
    nlinarith
  convert hbound using 1
  dsimp [M,certificateEncodingBits,certificateBits]
  congr 2
  omega

theorem denominatorRun_steps (x : WordInput) : (denominatorRun x).steps ≤ 20*x.bits+1 := by
  let f := fun p : WordPoint =>
    let a := BinaryWordArithmetic.compare [] p.1.den
    let b := BinaryWordArithmetic.compare [] p.2.den
    (⟨a.result.1 && b.result.1,a.steps+b.steps+1⟩ : Run Bool)
  have hf (p : WordPoint) : (f p).steps ≤ 10*p.bits+7 := by
    have ha := BinaryWordArithmetic.compare_steps [] p.1.den
    have hb := BinaryWordArithmetic.compare_steps [] p.2.den
    simp only [List.length_nil,Nat.zero_add] at ha hb
    simp only [f,WordPoint.bits,WordRat.bits]
    omega
  have h := allList_weighted f WordPoint.bits 10 7 x.points (fun p _ => hf p)
  have hn := x.length_le_bits
  change (allListRun f x.points).steps ≤ _
  unfold WordInput.bits at *
  omega

private theorem pow_le_pow8 (S r : ℕ) (hS : 1 ≤ S) (hr : r ≤ 8) : S^r ≤ S^8 :=
  Nat.pow_le_pow_right (by omega) hr

private theorem allRun_poly (N S C r : ℕ) (f : Fin N → Run Bool)
    (hS : 1 ≤ S) (hn : N+1 ≤ S) (h : ∀i,(f i).steps ≤ C*S^r) :
    (allRun N f).steps ≤ (C+2)*S^(r+1) := by
  have h0 := allRun_steps_le N (C*S^r) f h
  have hp : S ≤ S^(r+1) := by simpa using Nat.pow_le_pow_right (by omega : 0<S) (by omega : 1≤r+1)
  have hm := Nat.mul_le_mul_right (C*S^r) (show N≤S by omega)
  rw [pow_succ]
  rw [pow_succ] at hp
  nlinarith

private theorem sumUnary_poly (N S C r : ℕ) (f : Fin N → Run Counter)
    (hS : 1 ≤ S) (hn : N+1 ≤ S)
    (ht : ∀i,(f i).steps ≤ C*S^r) (hl : ∀i,(f i).value.length ≤ S^r) :
    (sumUnary N f).steps ≤ (C+4)*S^(r+1) ∧ (sumUnary N f).value.length ≤ S^(r+1) := by
  have h0 := sumUnary_steps_le N (C*S^r) (S^r) f ht hl
  have hL := sumUnary_length_le N (S^r) f hl
  have hp : S ≤ S^(r+1) := by simpa using Nat.pow_le_pow_right (by omega : 0<S) (by omega : 1≤r+1)
  have hm := Nat.mul_le_mul_right (C*S^r+S^r+2) (show N≤S by omega)
  have hM := Nat.mul_le_mul_right (S^r) (show N≤S by omega)
  rw [pow_succ] at hp ⊢
  constructor <;> nlinarith

private theorem env4_bounded (x : WordInput) (i j k l : Fin x.points.length) :
    (⟨i.val,j.val,k.val,l.val⟩ : Env).Bounded x.bits := by
  intro s
  have hn := x.length_le_bits
  cases s <;> simp only [Env.get] <;> omega

private theorem env3_bounded (x : WordInput) (i j k : Fin x.points.length) :
    (⟨i.val,j.val,k.val,0⟩ : Env).Bounded x.bits := by
  intro s
  have hn := x.length_le_bits
  cases s <;> simp only [Env.get] <;> omega

private theorem env2_bounded (x : WordInput) (i j : Fin x.points.length) :
    (⟨i.val,j.val,0,0⟩ : Env).Bounded x.bits := by
  intro s
  have hn := x.length_le_bits
  cases s <;> simp only [Env.get] <;> omega

theorem counterLeaf_length (x : WordInput) (c : Certificate) (b : BoolExpr) (e : Env) :
    (counterLeaf x c b e).value.length ≤ 1 := by
  dsimp only [counterLeaf]
  cases h : (b.runWord x c e).value <;> simp

theorem counterSweep_length_le (x : WordInput) (c : Certificate) (b : BoolExpr) :
    (counterSweep x c b x.points.length).value.length ≤ x.points.length^4 := by
  have h : (counterSweep x c b x.points.length).value.length ≤
      x.points.length*(x.points.length*(x.points.length*(x.points.length*1))) := by
    apply sumUnary_length_le
    intro i
    apply sumUnary_length_le
    intro j
    apply sumUnary_length_le
    intro k
    apply sumUnary_length_le
    intro l
    exact counterLeaf_length x c b _
  convert h using 1
  ring

theorem counterSweep_steps (x : WordInput) (c : Certificate) (b : BoolExpr) :
    (counterSweep x c b x.points.length).steps ≤ (b.timeScale+17)*(x.bits+certificateEncodingBits c+1)^6 := by
  let S := x.bits+certificateEncodingBits c+1
  have hS : 1≤S := by dsimp [S]; omega
  have hn : x.points.length+1≤S := by have h:=x.length_le_bits; dsimp [S]; omega
  have hSq : 1≤S^2 := by have h:=pow_pos (by omega : 0<S) 2; omega
  have h0 (i j k l : Fin x.points.length) :
      (counterLeaf x c b ⟨i.val,j.val,k.val,l.val⟩).steps ≤ (b.timeScale+1)*S^2 := by
    have h := b.runWord_steps x c _ (env4_bounded x i j k l)
    change _≤b.timeScale*S^2 at h
    simp only [counterLeaf]
    nlinarith
  have hL (i j k l : Fin x.points.length) :
      (counterLeaf x c b ⟨i.val,j.val,k.val,l.val⟩).value.length ≤ S^2 :=
    (counterLeaf_length x c b _).trans hSq
  have h1 (i j k : Fin x.points.length) := sumUnary_poly x.points.length S (b.timeScale+1) 2
    (fun l => counterLeaf x c b ⟨i.val,j.val,k.val,l.val⟩) hS hn (h0 i j k) (hL i j k)
  have h2 (i j : Fin x.points.length) := sumUnary_poly x.points.length S (b.timeScale+5) 3
    (fun k => sumUnary x.points.length (fun l => counterLeaf x c b ⟨i.val,j.val,k.val,l.val⟩)) hS hn
    (fun k => by simpa [Nat.add_assoc] using (h1 i j k).1) (fun k => (h1 i j k).2)
  have h3 (i : Fin x.points.length) := sumUnary_poly x.points.length S (b.timeScale+9) 4
    (fun j => sumUnary x.points.length (fun k => sumUnary x.points.length
      (fun l => counterLeaf x c b ⟨i.val,j.val,k.val,l.val⟩))) hS hn
    (fun j => by simpa [Nat.add_assoc] using (h2 i j).1) (fun j => (h2 i j).2)
  have h4 := sumUnary_poly x.points.length S (b.timeScale+13) 5
    (fun i => sumUnary x.points.length (fun j => sumUnary x.points.length (fun k => sumUnary x.points.length
      (fun l => counterLeaf x c b ⟨i.val,j.val,k.val,l.val⟩)))) hS hn
    (fun i => by simpa [Nat.add_assoc] using (h3 i).1) (fun i => (h3 i).2)
  simpa [counterSweep,Nat.add_assoc,S] using h4.1

def Code.timeScale : Code → ℕ
  | .shape => 100
  | .allPairs b | .allTriples b | .countQuadruplesLE b => b.timeScale+100000
  | .and a b => a.timeScale+b.timeScale+1

theorem Code.runWord_steps (p : Code) (x : WordInput) (c : Certificate) :
    (p.runWord x c x.points.length).steps ≤ p.timeScale*(x.bits+certificateEncodingBits c+1)^8 := by
  let S := x.bits+certificateEncodingBits c+1
  have hS : 1≤S := by dsimp [S]; omega
  have hn : x.points.length+1≤S := by have h:=x.length_le_bits; dsimp [S]; omega
  have h1 : 1≤S^8 := by have h:=pow_pos (by omega : 0<S) 8; omega
  induction p with
  | shape =>
    have h := shapeWordRun_steps x.points.length c
    have hp := pow_le_pow8 S 2 hS (by omega)
    have hlen : x.points.length+certificateEncodingBits c+1≤S := by
      dsimp [S]; have h:=x.length_le_bits; omega
    have h2 : (Code.shape.runWord x c x.points.length).steps≤10*S^2 := by
      apply h.trans
      gcongr
    simp only [timeScale]
    change _≤100*S^8
    nlinarith
  | allPairs b =>
    have h0 (i j : Fin x.points.length) := b.runWord_steps x c _ (env2_bounded x i j)
    have hA (i : Fin x.points.length) := allRun_poly x.points.length S b.timeScale 2
      (fun j => b.runWord x c ⟨i.val,j.val,0,0⟩) hS hn (h0 i)
    have hB := allRun_poly x.points.length S (b.timeScale+2) 3
      (fun i => allRun x.points.length (fun j => b.runWord x c ⟨i.val,j.val,0,0⟩)) hS hn hA
    have hp := pow_le_pow8 S 4 hS (by omega)
    have hb : (b.timeScale+2+2)*S^4≤(b.timeScale+100000)*S^8 := by
      exact Nat.mul_le_mul (by omega) hp
    exact hB.trans hb
  | allTriples b =>
    have h0 (i j k : Fin x.points.length) := b.runWord_steps x c _ (env3_bounded x i j k)
    have hA (i j : Fin x.points.length) := allRun_poly x.points.length S b.timeScale 2
      (fun k => b.runWord x c ⟨i.val,j.val,k.val,0⟩) hS hn (h0 i j)
    have hB (i : Fin x.points.length) := allRun_poly x.points.length S (b.timeScale+2) 3
      (fun j => allRun x.points.length (fun k => b.runWord x c ⟨i.val,j.val,k.val,0⟩)) hS hn (hA i)
    have hC := allRun_poly x.points.length S (b.timeScale+4) 4
      (fun i => allRun x.points.length (fun j => allRun x.points.length
        (fun k => b.runWord x c ⟨i.val,j.val,k.val,0⟩))) hS hn
      (fun i => by simpa [Nat.add_assoc] using hB i)
    have hp := pow_le_pow8 S 5 hS (by omega)
    have hb : (b.timeScale+4+2)*S^5≤(b.timeScale+100000)*S^8 := by
      exact Nat.mul_le_mul (by omega) hp
    exact hC.trans hb
  | countQuadruplesLE b =>
    have hC := counterSweep_steps x c b
    change _≤(b.timeScale+17)*S^6 at hC
    have hL := counterSweep_length_le x c b
    have ht : x.threshold.width≤x.bits := by unfold WordInput.bits; omega
    have hS4 : S≤S^4 := by simpa using Nat.pow_le_pow_right (by omega : 0<S) (by omega : 1≤4)
    have hN4 : x.points.length^4≤S^4 := by gcongr; omega
    have hT := thresholdRun_steps (counterSweep x c b x.points.length).value x.threshold
    have hsum : (counterSweep x c b x.points.length).value.length+x.threshold.width+1≤3*S^4 := by
      have hbits : x.bits+1≤S := by dsimp [S]; omega
      omega
    have hT' : (thresholdRun (counterSweep x c b x.points.length).value x.threshold).steps≤90000*S^8 := by
      apply hT.trans
      calc
        _ ≤ 10000*(3*S^4)^2 := by gcongr
        _ = _ := by ring
    have hp := pow_le_pow8 S 6 hS (by omega)
    have hC' : (counterSweep x c b x.points.length).steps≤(b.timeScale+17)*S^8 :=
      hC.trans (Nat.mul_le_mul_left _ hp)
    simp only [runWord,timeScale]
    change _≤(b.timeScale+100000)*S^8
    nlinarith
  | and a b iha ihb =>
    change _≤a.timeScale*S^8 at iha
    change _≤b.timeScale*S^8 at ihb
    simp only [runWord,timeScale]
    change _≤(a.timeScale+b.timeScale+1)*S^8
    nlinarith

/-- A fixed constant extracted from the finite verifier syntax. -/
def verifierTimeConstant : ℕ := verifier.timeScale+24

/-- Complete execution bound for every bit-word input and every certificate.
It includes invalid encodings/certificates and therefore is not merely a bound
on the accepting branch or the reduction image. -/
theorem wordVerifier_steps (x : WordInput) (c : Certificate) :
    (wordVerifier x c).steps ≤ verifierTimeConstant*(x.bits+certificateEncodingBits c+1)^8 := by
  let S := x.bits+certificateEncodingBits c+1
  have hS : 1≤S := by dsimp [S]; omega
  have hp : S≤S^8 := by simpa using Nat.pow_le_pow_right (by omega : 0<S) (by omega : 1≤8)
  have hd := denominatorRun_steps x
  have hv := verifier.runWord_steps x c
  change _≤verifier.timeScale*S^8 at hv
  have hx : x.bits+1≤S := by dsimp [S]; omega
  have hn := x.length_le_bits
  simp only [wordVerifier,lengthRun_value,lengthRun_steps,verifierTimeConstant]
  change _≤(verifier.timeScale+24)*S^8
  nlinarith

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.shapeWordRun_steps
#print axioms Q4.Candidate.DecisionVerifier.Program.denominatorRun_steps
#print axioms Q4.Candidate.DecisionVerifier.Program.counterSweep_length_le
#print axioms Q4.Candidate.DecisionVerifier.Program.counterSweep_steps
#print axioms Q4.Candidate.DecisionVerifier.Program.Code.runWord_steps
#print axioms Q4.Candidate.DecisionVerifier.Program.wordVerifier_steps
