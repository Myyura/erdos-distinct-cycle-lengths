import Q4.Candidate.DecisionVerifierRawProgram
import Q4.Candidate.BinaryWordArithmetic

/-! Boolean-word execution of the verifier's closed integer-expression syntax.
Signed values use two unsigned little-endian words.  No evaluator below calls
Int arithmetic or Rat normalization; those appear only in decoding semantics.
-/
namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate.DecisionVerifier
open Q4.Candidate

structure WordRat where
  num : BinaryWordArithmetic.SignedWord
  den : BinaryWordArithmetic.Word
  deriving Repr
abbrev WordPoint := WordRat × WordRat

def WordRat.raw (q : WordRat) : RawRat := (q.num.decode,BinaryWordArithmetic.value q.den)
def WordPoint.raw (p : WordPoint) : RawPoint := (p.1.raw,p.2.raw)
def WordRat.bits (q : WordRat) : ℕ := q.num.width+q.den.length+3
def WordPoint.bits (p : WordPoint) : ℕ := p.1.bits+p.2.bits+1

def wordOrigin : WordPoint := (⟨BinaryWordArithmetic.signedZero,[true]⟩,⟨BinaryWordArithmetic.signedZero,[true]⟩)

structure WordInput where
  points : List WordPoint
  threshold : BinaryWordArithmetic.SignedWord
  deriving Repr

def WordInput.raw (x : WordInput) : RawInput :=
  ⟨x.points.map WordPoint.raw,x.threshold.decode⟩
def WordInput.bits (x : WordInput) : ℕ :=
  16+x.threshold.width+(x.points.map WordPoint.bits).sum

def wordPointAt (x : WordInput) (e : Env) (s : Slot) : WordPoint :=
  (readList wordOrigin x.points (e.get s)).value

def wordCoordAt (x : WordInput) (e : Env) (s : Slot) : Axis → WordRat
  | .x => (wordPointAt x e s).1
  | .y => (wordPointAt x e s).2

theorem wordPointAt_raw (x : WordInput) (e : Env) (s : Slot) :
    (wordPointAt x e s).raw=rawPointAt x.raw e s := by
  simp only [wordPointAt,readList_value,rawPointAt,WordInput.raw,List.getElem?_map]
  cases h : x.points[e.get s]? with
  | none => rfl
  | some p => rfl

theorem wordCoordAt_raw (x : WordInput) (e : Env) (s : Slot) (a : Axis) :
    (wordCoordAt x e s a).raw=rawCoordAt x.raw e s a := by
  have h := wordPointAt_raw x e s
  cases a
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem WordInput.length_le_bits (x : WordInput) : x.points.length≤x.bits := by
  have h (ps : List WordPoint) : ps.length≤(ps.map WordPoint.bits).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have hp : 1≤p.bits := by unfold WordPoint.bits; omega
      omega
  have hp := h x.points
  unfold WordInput.bits
  omega

theorem wordPointAt_bits (x : WordInput) (e : Env) (s : Slot) :
    (wordPointAt x e s).bits≤x.bits := by
  simp only [wordPointAt,readList_value]
  cases he : x.points[e.get s]? with
  | none =>
    simp only [Option.getD_none]
    have h : wordOrigin.bits=9 := rfl
    rw [h]
    unfold WordInput.bits
    omega
  | some p =>
    simp only [Option.getD_some]
    have h : p.bits≤(x.points.map WordPoint.bits).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨p,List.mem_of_getElem? he,rfl⟩)
    unfold WordInput.bits
    omega

theorem wordCoordAt_bounds (x : WordInput) (e : Env) (s : Slot) (a : Axis) :
    (wordCoordAt x e s a).num.width≤x.bits ∧ (wordCoordAt x e s a).den.length≤x.bits := by
  have h := wordPointAt_bits x e s
  unfold WordPoint.bits WordRat.bits at h
  cases a <;> simp only [wordCoordAt] <;> omega

/-- The only expression branches perform explicit word operations or list
traversals.  The cost is accumulated from their concrete recursive counters. -/
def IntExpr.runWord (x : WordInput) (e : Env) : IntExpr → BinaryWordArithmetic.Run BinaryWordArithmetic.SignedWord
  | .zero => ⟨BinaryWordArithmetic.signedZero,1⟩
  | .num s a =>
    let p := readList wordOrigin x.points (e.get s)
    let q := match a with | .x => p.value.1 | .y => p.value.2
    ⟨q.num,p.steps+1⟩
  | .den s a =>
    let p := readList wordOrigin x.points (e.get s)
    let q := match a with | .x => p.value.1 | .y => p.value.2
    ⟨⟨q.den,[]⟩,p.steps+1⟩
  | .sub l r =>
    let a := l.runWord x e; let b := r.runWord x e
    let z := BinaryWordArithmetic.signedSub a.result b.result
    ⟨z.result,a.steps+b.steps+z.steps+1⟩
  | .mul l r =>
    let a := l.runWord x e; let b := r.runWord x e
    let z := BinaryWordArithmetic.signedMul a.result b.result
    ⟨z.result,a.steps+b.steps+z.steps+1⟩

theorem IntExpr.runWord_correct (r : IntExpr) (x : WordInput) (e : Env) :
    (r.runWord x e).result.decode=r.evalRaw x.raw e := by
  induction r with
  | zero => rfl
  | num s a =>
    have h := congrArg Prod.fst (wordCoordAt_raw x e s a)
    cases a <;> exact h
  | den s a =>
    have h := congrArg Prod.snd (wordCoordAt_raw x e s a)
    cases a <;> simpa [runWord,evalRaw,wordCoordAt,wordPointAt,BinaryWordArithmetic.SignedWord.decode,
      WordRat.raw,BinaryWordArithmetic.value] using congrArg (fun n : ℕ => (n:ℤ)) h
  | sub l r ihl ihr => simp only [runWord,BinaryWordArithmetic.signedSub_decode,evalRaw,ihl,ihr]
  | mul l r ihl ihr => simp only [runWord,BinaryWordArithmetic.signedMul_decode,evalRaw,ihl,ihr]

/-- Syntactic, input-independent constants.  They are derived by recursion on
syntax; users cannot attach an arbitrary runtime assertion to a function. -/
def IntExpr.widthScale : IntExpr → ℕ
  | .zero | .num _ _ | .den _ _ => 1
  | .sub l r | .mul l r => 8*(l.widthScale+r.widthScale+1)

def IntExpr.timeScale : IntExpr → ℕ
  | .zero | .num _ _ | .den _ _ => 2
  | .sub l r | .mul l r => l.timeScale+r.timeScale+400*(l.widthScale+r.widthScale+1)^2+1

theorem IntExpr.runWord_width (r : IntExpr) (x : WordInput) (e : Env) :
    (r.runWord x e).result.width≤r.widthScale*(x.bits+1) := by
  induction r with
  | zero => simp [runWord,widthScale,BinaryWordArithmetic.signedZero,BinaryWordArithmetic.SignedWord.width]
  | num s a =>
    have h := (wordCoordAt_bounds x e s a).1
    cases a <;> simpa [runWord,widthScale,wordCoordAt,wordPointAt] using h.trans (Nat.le_succ _)
  | den s a =>
    have h := (wordCoordAt_bounds x e s a).2
    cases a <;> simpa [runWord,widthScale,wordCoordAt,wordPointAt,BinaryWordArithmetic.SignedWord.width] using h.trans (Nat.le_succ _)
  | sub l r ihl ihr =>
    have h := BinaryWordArithmetic.signedSub_width (l.runWord x e).result (r.runWord x e).result
    simp only [runWord,widthScale]
    nlinarith
  | mul l r ihl ihr =>
    have h := BinaryWordArithmetic.signedMul_width (l.runWord x e).result (r.runWord x e).result
    simp only [runWord,widthScale]
    nlinarith

theorem IntExpr.runWord_steps (r : IntExpr) (x : WordInput) (e : Env) :
    (r.runWord x e).steps≤r.timeScale*(x.bits+1)^2 := by
  induction r with
  | zero =>
    simp only [runWord,timeScale]
    have h : 0 < (x.bits+1)^2 := pow_pos (Nat.succ_pos _) _
    omega
  | num s a =>
    have h := readList_steps wordOrigin x.points (e.get s)
    have hn := x.length_le_bits
    simp only [runWord,timeScale]
    nlinarith
  | den s a =>
    have h := readList_steps wordOrigin x.points (e.get s)
    have hn := x.length_le_bits
    simp only [runWord,timeScale]
    nlinarith
  | sub l r ihl ihr =>
    have hwL := l.runWord_width x e
    have hwR := r.runWord_width x e
    have hop := BinaryWordArithmetic.signedSub_steps (l.runWord x e).result (r.runWord x e).result
    have hs : (l.runWord x e).result.width+(r.runWord x e).result.width+1≤
        (l.widthScale+r.widthScale+1)*(x.bits+1) := by nlinarith
    have hb : (BinaryWordArithmetic.signedSub (l.runWord x e).result (r.runWord x e).result).steps ≤
        400*((l.widthScale+r.widthScale+1)*(x.bits+1))^2 := by
      calc
        _ ≤ 400*((l.runWord x e).result.width+(r.runWord x e).result.width+1)^2 := by nlinarith
        _ ≤ _ := by gcongr
    simp only [runWord,timeScale]
    nlinarith [sq_nonneg (x.bits:ℤ)]
  | mul l r ihl ihr =>
    have hwL := l.runWord_width x e
    have hwR := r.runWord_width x e
    have hs : (l.runWord x e).result.width+(r.runWord x e).result.width+1≤
        (l.widthScale+r.widthScale+1)*(x.bits+1) := by nlinarith
    have hb : (BinaryWordArithmetic.signedMul (l.runWord x e).result (r.runWord x e).result).steps ≤
        400*((l.widthScale+r.widthScale+1)*(x.bits+1))^2 := by
      apply (BinaryWordArithmetic.signedMul_steps _ _).trans
      gcongr
    simp only [runWord,timeScale]
    nlinarith

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.IntExpr.runWord_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.IntExpr.runWord_width
#print axioms Q4.Candidate.DecisionVerifier.Program.IntExpr.runWord_steps
