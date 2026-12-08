import Q4.Candidate.DecisionVerifierBitProgram

/-! Execution of Boolean syntax, bounded loops, and an explicit unary crossing
counter.  The final counter is converted to Boolean binary digits by repeated
verified word addition.  Thus no unbounded natural/integer arithmetic is used
as an uncosted semantic leaf. -/
namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate Q4.Candidate.DecisionVerifier

/-- A structural comparison of bounded unary loop indices. -/
def unaryCompare : ℕ → ℕ → Run (Bool × Bool)
  | 0,0 => ⟨(false,true),1⟩
  | 0,_+1 => ⟨(true,false),1⟩
  | _+1,0 => ⟨(false,false),1⟩
  | i+1,j+1 => let r := unaryCompare i j; ⟨r.value,r.steps+1⟩

theorem unaryCompare_correct (i j : ℕ) :
    ((unaryCompare i j).value.1=true ↔ i<j) ∧
    ((unaryCompare i j).value.2=true ↔ i=j) := by
  induction i generalizing j with
  | zero => cases j <;> simp [unaryCompare]
  | succ i ih => cases j with
    | zero => simp [unaryCompare]
    | succ j => simpa [unaryCompare] using ih j

theorem unaryCompare_steps (i j : ℕ) : (unaryCompare i j).steps ≤ i+j+1 := by
  induction i generalizing j with
  | zero => cases j <;> simp [unaryCompare]
  | succ i ih => cases j with
    | zero => simp [unaryCompare]
    | succ j => have h := ih j; simp only [unaryCompare]; omega

def Env.Bounded (e : Env) (n : ℕ) : Prop := ∀s,e.get s ≤ n

def BoolExpr.runWord (x : WordInput) (cert : Certificate) (e : Env) : BoolExpr → Run Bool
  | .indexEq a b => let r := unaryCompare (e.get a) (e.get b); ⟨r.value.2,r.steps⟩
  | .indexLt a b => let r := unaryCompare (e.get a) (e.get b); ⟨r.value.1,r.steps⟩
  | .intZero q =>
    let r := q.runWord x e
    let z := BinaryWordArithmetic.signedCompare r.result BinaryWordArithmetic.signedZero
    ⟨z.result.2,r.steps+z.steps+1⟩
  | .intNeg q =>
    let r := q.runWord x e
    let z := BinaryWordArithmetic.signedCompare r.result BinaryWordArithmetic.signedZero
    ⟨z.result.1,r.steps+z.steps+1⟩
  | .colorEq a b c d =>
    let r := readColor cert (e.get a) (e.get b)
    let s := readColor cert (e.get c) (e.get d)
    ⟨r.value==s.value,r.steps+s.steps+1⟩
  | .and a b =>
    let r := a.runWord x cert e; let s := b.runWord x cert e
    ⟨r.value && s.value,r.steps+s.steps+1⟩
  | .or a b =>
    let r := a.runWord x cert e; let s := b.runWord x cert e
    ⟨r.value || s.value,r.steps+s.steps+1⟩
  | .not a => let r := a.runWord x cert e; ⟨!r.value,r.steps+1⟩

theorem BoolExpr.runWord_correct (b : BoolExpr) (x : WordInput) (cert : Certificate) (e : Env) :
    (b.runWord x cert e).value=b.evalRaw x.raw cert e := by
  induction b with
  | indexEq a b =>
    apply Bool.eq_iff_iff.mpr
    simpa [runWord,evalRaw] using (unaryCompare_correct (e.get a) (e.get b)).2
  | indexLt a b =>
    apply Bool.eq_iff_iff.mpr
    simpa [runWord,evalRaw] using (unaryCompare_correct (e.get a) (e.get b)).1
  | intZero q =>
    apply Bool.eq_iff_iff.mpr
    have h := (BinaryWordArithmetic.signedCompare_correct (q.runWord x e).result BinaryWordArithmetic.signedZero).2
    simpa [runWord,evalRaw,IntExpr.runWord_correct,BinaryWordArithmetic.signedZero_decode] using h
  | intNeg q =>
    apply Bool.eq_iff_iff.mpr
    have h := (BinaryWordArithmetic.signedCompare_correct (q.runWord x e).result BinaryWordArithmetic.signedZero).1
    simpa [runWord,evalRaw,IntExpr.runWord_correct,BinaryWordArithmetic.signedZero_decode] using h
  | colorEq a b c d =>
    apply Bool.eq_iff_iff.mpr
    simp [runWord,evalRaw,readColor_value]
  | and a b iha ihb => simp [runWord,evalRaw,iha,ihb]
  | or a b iha ihb => simp [runWord,evalRaw,iha,ihb]
  | not a iha => simp [runWord,evalRaw,iha]

def BoolExpr.timeScale : BoolExpr → ℕ
  | .indexEq _ _ | .indexLt _ _ | .colorEq _ _ _ _ => 3
  | .intZero q | .intNeg q => q.timeScale+20*q.widthScale+31
  | .and a b | .or a b => a.timeScale+b.timeScale+1
  | .not a => a.timeScale+1

theorem BoolExpr.runWord_steps (b : BoolExpr) (x : WordInput) (cert : Certificate) (e : Env)
    (he : e.Bounded x.bits) :
    (b.runWord x cert e).steps ≤ b.timeScale*(x.bits+certificateEncodingBits cert+1)^2 := by
  let S := x.bits+certificateEncodingBits cert+1
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hsq : S ≤ S^2 := by nlinarith
  have hx : x.bits+1 ≤ S := by dsimp [S]; omega
  induction b with
  | indexEq a b =>
    have h := unaryCompare_steps (e.get a) (e.get b)
    have ha := he a; have hb := he b
    simp only [runWord,timeScale]
    change (unaryCompare (e.get a) (e.get b)).steps ≤ 3*S^2
    omega
  | indexLt a b =>
    have h := unaryCompare_steps (e.get a) (e.get b)
    have ha := he a; have hb := he b
    simp only [runWord,timeScale]
    change (unaryCompare (e.get a) (e.get b)).steps ≤ 3*S^2
    omega
  | intZero q =>
    have hw := q.runWord_width x e
    have ht := q.runWord_steps x e
    have hc := BinaryWordArithmetic.signedCompare_steps (q.runWord x e).result BinaryWordArithmetic.signedZero
    have hw' : (q.runWord x e).result.width ≤ q.widthScale*S^2 := by
      apply hw.trans
      gcongr
      exact hx.trans hsq
    have ht' : (q.runWord x e).steps ≤ q.timeScale*S^2 := by
      apply ht.trans
      gcongr
    have hz : BinaryWordArithmetic.signedZero.width=0 := rfl
    rw [hz,Nat.add_zero] at hc
    simp only [runWord,timeScale]
    change _ ≤ (q.timeScale+20*q.widthScale+31)*S^2
    nlinarith
  | intNeg q =>
    have hw := q.runWord_width x e
    have ht := q.runWord_steps x e
    have hc := BinaryWordArithmetic.signedCompare_steps (q.runWord x e).result BinaryWordArithmetic.signedZero
    have hw' : (q.runWord x e).result.width ≤ q.widthScale*S^2 := by
      apply hw.trans
      gcongr
      exact hx.trans hsq
    have ht' : (q.runWord x e).steps ≤ q.timeScale*S^2 := by
      apply ht.trans
      gcongr
    have hz : BinaryWordArithmetic.signedZero.width=0 := rfl
    rw [hz,Nat.add_zero] at hc
    simp only [runWord,timeScale]
    change _ ≤ (q.timeScale+20*q.widthScale+31)*S^2
    nlinarith
  | colorEq a b c d =>
    have h1 := readColor_steps_general cert (e.get a) (e.get b)
    have h2 := readColor_steps_general cert (e.get c) (e.get d)
    have hC : certificateEncodingBits cert+1 ≤ S := by dsimp [S]; omega
    simp only [runWord,timeScale]
    change _ ≤ 3*S^2
    omega
  | and a b iha ihb =>
    change _ ≤ a.timeScale*S^2 at iha
    change _ ≤ b.timeScale*S^2 at ihb
    simp only [runWord,timeScale]
    change _ ≤ (a.timeScale+b.timeScale+1)*S^2
    nlinarith
  | or a b iha ihb =>
    change _ ≤ a.timeScale*S^2 at iha
    change _ ≤ b.timeScale*S^2 at ihb
    simp only [runWord,timeScale]
    change _ ≤ (a.timeScale+b.timeScale+1)*S^2
    nlinarith
  | not a iha =>
    change _ ≤ a.timeScale*S^2 at iha
    simp only [runWord,timeScale]
    change _ ≤ (a.timeScale+1)*S^2
    nlinarith

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.BoolExpr.runWord_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.BoolExpr.runWord_steps
