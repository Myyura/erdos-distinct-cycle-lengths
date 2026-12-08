import Q4.Candidate.DecisionVerifierBitCounter

namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate Q4.Candidate.DecisionVerifier

/-- Shape validation compares structural unary lengths by explicit recursion. -/
def shapeWordRun (N : ℕ) (c : Certificate) : Run Bool :=
  let outer := lengthRun c
  let cmp := unaryCompare outer.value N
  let rows := allListRun (fun row : List Bool =>
    let n := lengthRun row
    let t := unaryCompare n.value N
    (⟨t.value.2,n.steps+t.steps+1⟩ : Run Bool)) c
  ⟨cmp.value.2 && rows.value,outer.steps+cmp.steps+rows.steps+1⟩

theorem shapeWordRun_correct (N : ℕ) (c : Certificate) :
    (shapeWordRun N c).value=certificateShape N c := by
  apply Bool.eq_iff_iff.mpr
  simp only [shapeWordRun,certificateShape,Bool.and_eq_true,allListRun_value,List.all_eq_true,
    decide_eq_true_eq,lengthRun_value]
  simp only [(unaryCompare_correct _ _).2]

def counterLeaf (x : WordInput) (cert : Certificate) (b : BoolExpr) (e : Env) : Run Counter :=
  let r := b.runWord x cert e
  ⟨if r.value then [()] else [],r.steps+1⟩

def counterSweep (x : WordInput) (cert : Certificate) (b : BoolExpr) (N : ℕ) : Run Counter :=
  sumUnary N (fun i => sumUnary N (fun j =>
    sumUnary N (fun k => sumUnary N (fun l =>
      counterLeaf x cert b ⟨i.val,j.val,k.val,l.val⟩))))

theorem counterSweep_length (x : WordInput) (cert : Certificate) (b : BoolExpr) :
    (counterSweep x cert b x.points.length).value.length =
      sumLoop x.points.length (fun i => sumLoop x.points.length (fun j =>
        sumLoop x.points.length (fun k => sumLoop x.points.length (fun l =>
          if b.evalRaw x.raw cert ⟨i.val,j.val,k.val,l.val⟩ then 1 else 0)))) := by
  simp only [counterSweep,sumUnary_length,counterLeaf,BoolExpr.runWord_correct]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  funext l
  split <;> rfl

def Code.runWord (x : WordInput) (c : Certificate) (N : ℕ) : Code → Run Bool
  | .shape => shapeWordRun N c
  | .allPairs b => allRun N (fun i => allRun N
      (fun j => b.runWord x c ⟨i.val,j.val,0,0⟩))
  | .allTriples b => allRun N (fun i => allRun N
      (fun j => allRun N (fun k => b.runWord x c ⟨i.val,j.val,k.val,0⟩)))
  | .countQuadruplesLE b =>
    let count := counterSweep x c b N
    let threshold := thresholdRun count.value x.threshold
    ⟨threshold.value,count.steps+threshold.steps+1⟩
  | .and l r =>
    let a := l.runWord x c N; let b := r.runWord x c N
    ⟨a.value && b.value,a.steps+b.steps+1⟩

private theorem all2_len (n m : ℕ) (h : n=m) (f : ℕ → ℕ → Bool) :
    allLoop n (fun i => allLoop n (fun j => f i.val j.val)) =
      allLoop m (fun i => allLoop m (fun j => f i.val j.val)) := by subst m; rfl
private theorem all3_len (n m : ℕ) (h : n=m) (f : ℕ → ℕ → ℕ → Bool) :
    allLoop n (fun i => allLoop n (fun j => allLoop n (fun k => f i.val j.val k.val))) =
      allLoop m (fun i => allLoop m (fun j => allLoop m (fun k => f i.val j.val k.val))) := by subst m; rfl
private theorem sum4_len (n m : ℕ) (h : n=m) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumLoop n (fun i => sumLoop n (fun j => sumLoop n (fun k => sumLoop n (fun l => f i.val j.val k.val l.val)))) =
      sumLoop m (fun i => sumLoop m (fun j => sumLoop m (fun k => sumLoop m (fun l => f i.val j.val k.val l.val)))) := by subst m; rfl

theorem Code.runWord_correct (p : Code) (x : WordInput) (c : Certificate) :
    (p.runWord x c x.points.length).value=p.evalRaw x.raw c := by
  have hn : x.points.length=x.raw.points.length := by simp [WordInput.raw]
  induction p with
  | shape => simp [runWord,evalRaw,shapeWordRun_correct,WordInput.raw]
  | allPairs b =>
    simp only [runWord,allRun_value,BoolExpr.runWord_correct,evalRaw]
    exact all2_len _ _ hn (fun i j => b.evalRaw x.raw c ⟨i,j,0,0⟩)
  | allTriples b =>
    simp only [runWord,allRun_value,BoolExpr.runWord_correct,evalRaw]
    exact all3_len _ _ hn (fun i j k => b.evalRaw x.raw c ⟨i,j,k,0⟩)
  | countQuadruplesLE b =>
    apply Bool.eq_iff_iff.mpr
    simp only [runWord,evalRaw,decide_eq_true_eq,thresholdRun_correct,counterSweep_length]
    rw [sum4_len _ _ hn (fun i j k l => if b.evalRaw x.raw c ⟨i,j,k,l⟩ then 1 else 0)]
    rfl
  | and a b iha ihb => simp [runWord,evalRaw,iha,ihb]

/-- An explicit denominator-format check: both denominator words must decode
as positive.  Leading zeroes and unreduced fractions remain valid. -/
def denominatorRun (x : WordInput) : Run Bool :=
  allListRun (fun p : WordPoint =>
    let a := BinaryWordArithmetic.compare [] p.1.den
    let b := BinaryWordArithmetic.compare [] p.2.den
    ⟨a.result.1 && b.result.1,a.steps+b.steps+1⟩) x.points

theorem denominatorRun_correct (x : WordInput) :
    (denominatorRun x).value=true ↔ x.raw.Valid := by
  simp only [denominatorRun,allListRun_value,List.all_eq_true,Bool.and_eq_true,
    (BinaryWordArithmetic.compare_correct _ _).1,BinaryWordArithmetic.value,
    WordInput.raw,RawInput.Valid,List.forall_mem_map,WordPoint.raw,WordRat.raw]

/-- Cache the point-table size by an actual list traversal. Every bounded
loop below receives that cached unary value; the traversal and cache binding
are included in the generated charge. -/
def wordVerifier (x : WordInput) (c : Certificate) : Run Bool :=
  let size := lengthRun x.points
  let valid := denominatorRun x
  let result := verifier.runWord x c size.value
  ⟨valid.value && result.value,size.steps+valid.steps+result.steps+2⟩

theorem wordVerifier_correct (x : WordInput) (c : Certificate) :
    (wordVerifier x c).value=true ↔ x.raw.Valid ∧ verify x.raw.decode c=true := by
  simp only [wordVerifier,lengthRun_value,Bool.and_eq_true,denominatorRun_correct,Code.runWord_correct]
  constructor
  · rintro ⟨hv,hc⟩
    exact ⟨hv,by simpa only [verifier_raw_eval x.raw hv] using hc⟩
  · rintro ⟨hv,hc⟩
    exact ⟨hv,by simpa only [verifier_raw_eval x.raw hv] using hc⟩

theorem wordVerifier_accepts_iff (x : WordInput) :
    (∃c : Certificate,(wordVerifier x c).value=true) ↔
      x.raw.Valid ∧ Legal (coordinates x.raw.decode) ∧
        ∃chi : CompleteDrawing.Inner x.raw.decode.points.length → Bool,
          CompleteInput.plainEnergy (coordinates x.raw.decode) chi ≤ (x.raw.decode.threshold:ℝ) := by
  simp only [wordVerifier_correct,exists_and_left,accepts_iff]

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.Code.runWord_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.wordVerifier_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.wordVerifier_accepts_iff
