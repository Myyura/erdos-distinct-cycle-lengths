import Q4.Candidate.DecisionVerifierBitExecution

namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate Q4.Candidate.DecisionVerifier

/-- The crossing counter is an explicit unary list, not an uncosted Nat value. -/
abbrev Counter := List Unit

def appendCounter : Counter → Counter → Run Counter
  | [],bs => ⟨bs,1⟩
  | a::as,bs => let r := appendCounter as bs; ⟨a::r.value,r.steps+1⟩

theorem appendCounter_value (as bs : Counter) : (appendCounter as bs).value=as++bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [appendCounter,ih]

theorem appendCounter_steps (as bs : Counter) : (appendCounter as bs).steps=as.length+1 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [appendCounter,ih]

def sumUnary : (N : ℕ) → (Fin N → Run Counter) → Run Counter
  | 0,_ => ⟨[],1⟩
  | N+1,f =>
    let tail := sumUnary N (fun i => f i.castSucc)
    let head := f (Fin.last N)
    let a := appendCounter head.value tail.value
    ⟨a.value,tail.steps+head.steps+a.steps+1⟩

theorem sumUnary_length (N : ℕ) (f : Fin N → Run Counter) :
    (sumUnary N f).value.length=sumLoop N (fun i => (f i).value.length) := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sumUnary,sumLoop,appendCounter_value,ih,Nat.add_comm]

theorem sumUnary_length_le (N B : ℕ) (f : Fin N → Run Counter)
    (h : ∀i,(f i).value.length ≤ B) : (sumUnary N f).value.length ≤ N*B := by
  rw [sumUnary_length,sumLoop_eq_sum]
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h i)
  simpa using hs

theorem sumUnary_steps (N : ℕ) (f : Fin N → Run Counter) :
    (sumUnary N f).steps = sumLoop N (fun i => (f i).steps+(f i).value.length+2)+1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [sumUnary,sumLoop,appendCounter_steps,ih]; omega

theorem sumUnary_steps_le (N T B : ℕ) (f : Fin N → Run Counter)
    (ht : ∀i,(f i).steps ≤ T) (hb : ∀i,(f i).value.length ≤ B) :
    (sumUnary N f).steps ≤ N*(T+B+2)+1 := by
  rw [sumUnary_steps,sumLoop_eq_sum]
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    Nat.add_le_add_right (Nat.add_le_add (ht i) (hb i)) 2)
  simpa using Nat.add_le_add_right hs 1

def unaryToWord : Counter → BinaryWordArithmetic.Run BinaryWordArithmetic.Word
  | [] => ⟨[],1⟩
  | _::as =>
    let r := unaryToWord as
    let a := BinaryWordArithmetic.add r.result [true]
    ⟨a.result,r.steps+a.steps+1⟩

theorem unaryToWord_value (as : Counter) :
    BinaryWordArithmetic.value (unaryToWord as).result=as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [unaryToWord,BinaryWordArithmetic.add_value,BinaryWordArithmetic.value,
      BinaryWordArithmetic.bit,ih]

theorem unaryToWord_length (as : Counter) : (unaryToWord as).result.length ≤ 2*as.length := by
  induction as with
  | nil => simp [unaryToWord]
  | cons a as ih =>
    have h := BinaryWordArithmetic.add_length (unaryToWord as).result [true]
    simp only [unaryToWord,List.length_cons,List.length_nil] at *
    omega

theorem unaryToWord_steps (as : Counter) : (unaryToWord as).steps ≤ 40*(as.length+1)^2 := by
  induction as with
  | nil => simp [unaryToWord]
  | cons a as ih =>
    have hs := BinaryWordArithmetic.add_steps (unaryToWord as).result [true]
    have hl := unaryToWord_length as
    simp only [unaryToWord,List.length_cons,List.length_nil] at *
    nlinarith

def signedTwo : BinaryWordArithmetic.SignedWord := ⟨[false,true],[]⟩

def thresholdRun (as : Counter) (threshold : BinaryWordArithmetic.SignedWord) : Run Bool :=
  let a := unaryToWord as
  let t := BinaryWordArithmetic.signedMul signedTwo threshold
  let c := BinaryWordArithmetic.signedCompare ⟨a.result,[]⟩ t.result
  ⟨c.result.1 || c.result.2,a.steps+t.steps+c.steps+1⟩

theorem thresholdRun_correct (as : Counter) (threshold : BinaryWordArithmetic.SignedWord) :
    (thresholdRun as threshold).value=true ↔ (as.length:ℤ) ≤ 2*threshold.decode := by
  have h := BinaryWordArithmetic.signedCompare_correct
    (⟨(unaryToWord as).result,[]⟩ : BinaryWordArithmetic.SignedWord)
    (BinaryWordArithmetic.signedMul signedTwo threshold).result
  have hz : signedTwo.decode=2 := rfl
  rw [BinaryWordArithmetic.signedMul_decode,hz] at h
  have hcount : (⟨(unaryToWord as).result,[]⟩ : BinaryWordArithmetic.SignedWord).decode=(as.length:ℤ) := by
    simp [BinaryWordArithmetic.SignedWord.decode,unaryToWord_value,BinaryWordArithmetic.value]
  rw [hcount] at h
  simp only [thresholdRun,Bool.or_eq_true]
  rw [h.1,h.2]
  omega

theorem thresholdRun_steps (as : Counter) (threshold : BinaryWordArithmetic.SignedWord) :
    (thresholdRun as threshold).steps ≤ 10000*(as.length+threshold.width+1)^2 := by
  have ha := unaryToWord_steps as
  have hl := unaryToWord_length as
  have ht := BinaryWordArithmetic.signedMul_steps signedTwo threshold
  have htl := BinaryWordArithmetic.signedMul_width signedTwo threshold
  have hc := BinaryWordArithmetic.signedCompare_steps
    (⟨(unaryToWord as).result,[]⟩ : BinaryWordArithmetic.SignedWord)
    (BinaryWordArithmetic.signedMul signedTwo threshold).result
  have hw : signedTwo.width=2 := rfl
  rw [hw] at ht htl
  change _ ≤ 20*((unaryToWord as).result.length+(BinaryWordArithmetic.signedMul signedTwo threshold).result.width)+30 at hc
  simp only [thresholdRun]
  nlinarith

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.sumUnary_steps
#print axioms Q4.Candidate.DecisionVerifier.Program.unaryToWord_value
#print axioms Q4.Candidate.DecisionVerifier.Program.unaryToWord_steps
#print axioms Q4.Candidate.DecisionVerifier.Program.thresholdRun_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.thresholdRun_steps
