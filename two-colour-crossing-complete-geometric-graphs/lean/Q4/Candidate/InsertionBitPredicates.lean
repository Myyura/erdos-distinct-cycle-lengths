import Q4.Candidate.RawRatExpression
import Q4.Candidate.EffectiveInsertion

/-! Executable insertion predicates on unreduced Boolean-word coordinates.
The old point store is a list: every read in the two nested traversals is
charged. Rational equality and orientation use the binary arithmetic
interpreter, with no native rational computation in executable definitions. -/
namespace Q4.Candidate.InsertionBit
open Q4.Candidate.BinaryWordArithmetic
open Q4.Candidate.RawRatExpression
open Q4.Candidate.ConvexSeparation

abbrev RawPoint := RawRat × RawRat
def RawPoint.decode (p : RawPoint) : Point := (p.1.decode,p.2.decode)
def RawPoint.Valid (p : RawPoint) : Prop := p.1.Valid ∧ p.2.Valid
def RawPoint.width (p : RawPoint) : ℕ := max p.1.width p.2.width

def pointEq (a b : RawPoint) : Run Bool :=
  let x := rawCompare a.1 b.1
  let y := rawCompare a.2 b.2
  ⟨x.result.2 && y.result.2,x.steps+y.steps+3⟩

theorem pointEq_correct (a b : RawPoint) (ha : a.Valid) (hb : b.Valid) :
    (pointEq a b).result=true ↔ a.decode=b.decode := by
  simp only [pointEq,Bool.and_eq_true,(rawCompare_correct _ _ ha.1 hb.1).2,
    (rawCompare_correct _ _ ha.2 hb.2).2,RawPoint.decode,Prod.mk.injEq]

theorem pointEq_steps (a b : RawPoint) (L : ℕ) (ha : a.width≤L) (hb : b.width≤L) :
    (pointEq a b).steps≤2003*(2*L+1)^2 := by
  have hx := rawCompare_steps a.1 b.1
  have hy := rawCompare_steps a.2 b.2
  have hab : a.1.width+b.1.width+1≤2*L+1 := by
    dsimp [RawPoint.width] at ha hb; omega
  have hab' : a.2.width+b.2.width+1≤2*L+1 := by
    dsimp [RawPoint.width] at ha hb; omega
  have hx' : (rawCompare a.1 b.1).steps≤1000*(2*L+1)^2 := hx.trans (by gcongr)
  have hy' : (rawCompare a.2 b.2).steps≤1000*(2*L+1)^2 := hy.trans (by gcongr)
  simp only [pointEq]
  nlinarith

def orientRun (a b p : RawPoint) : Run RawRat :=
  let r := eval [a.1,a.2,b.1,b.2,p.1,p.2] orientationCode
  ⟨r.result,r.steps+7⟩

theorem orientRun_valid (a b p : RawPoint) (ha : a.Valid) (hb : b.Valid) (hp : p.Valid) :
    (orientRun a b p).result.Valid := by
  dsimp only [orientRun]
  apply eval_valid
  simpa only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq] using
    And.intro ha.1 (And.intro ha.2 (And.intro hb.1 (And.intro hb.2 (And.intro hp.1 hp.2))))

theorem orientRun_correct (a b p : RawPoint) (ha : a.Valid) (hb : b.Valid) (hp : p.Valid) :
    (orientRun a b p).result.decode=orient a.decode b.decode p.decode := by
  dsimp only [orientRun]
  apply (eval_correct _ ?_ orientationCode).trans
  · rfl
  · simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨ha.1,ha.2,hb.1,hb.2,hp.1,hp.2⟩

theorem orientRun_resources (a b p : RawPoint) (L : ℕ) (hL : 1≤L)
    (ha : a.Valid) (hb : b.Valid) (hp : p.Valid)
    (hwa : a.width≤L) (hwb : b.width≤L) (hwp : p.width≤L) :
    (orientRun a b p).result.width≤8*L+5 ∧
    (orientRun a b p).steps≤75010*(8*L+12)^2 := by
  have hv : ∀x∈[a.1,a.2,b.1,b.2,p.1,p.2],x.Valid := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨ha.1,ha.2,hb.1,hb.2,hp.1,hp.2⟩
  have hw : ∀x∈[a.1,a.2,b.1,b.2,p.1,p.2],x.width≤L := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
    dsimp [RawPoint.width] at hwa hwb hwp
    omega
  have hw' := eval_width _ L hL hv hw orientationCode
  have hs := eval_steps _ L hL hv hw orientationCode
  constructor
  · simpa only [orientRun,orientationCode_budget] using hw'
  · simp only [orientationCode_budget,orientationCode_nodes,List.length_cons,List.length_nil] at hs
    have hh : (eval [a.1,a.2,b.1,b.2,p.1,p.2] orientationCode).steps≤75000*(8*L+12)^2 := by
      convert hs using 1; ring
    dsimp only [orientRun]
    nlinarith

def pairOK (a b p : RawPoint) : Run Bool :=
  let e := pointEq a b
  let o := orientRun a b p
  let z := rawCompare o.result rawZero
  ⟨e.result || !z.result.2,e.steps+o.steps+z.steps+4⟩

theorem pairOK_correct (a b p : RawPoint) (ha : a.Valid) (hb : b.Valid) (hp : p.Valid) :
    (pairOK a b p).result=true ↔ (a.decode≠b.decode → orient a.decode b.decode p.decode≠0) := by
  have he := pointEq_correct a b ha hb
  have hz := (rawCompare_correct (orientRun a b p).result rawZero
    (orientRun_valid a b p ha hb hp) rawZero_valid).2
  rw [orientRun_correct a b p ha hb hp,rawZero_decode] at hz
  simp only [pairOK,Bool.or_eq_true,Bool.not_eq_true']
  have hzf : (rawCompare (orientRun a b p).result rawZero).result.2=false ↔
      orient a.decode b.decode p.decode≠0 := by
    simp only [Bool.eq_false_iff]
    exact not_congr hz
  rw [he,hzf]
  tauto

def predicateBudget (L : ℕ) : ℕ := 100000*(8*L+12)^2

theorem pairOK_steps (a b p : RawPoint) (L : ℕ) (hL : 1≤L)
    (ha : a.Valid) (hb : b.Valid) (hp : p.Valid)
    (hwa : a.width≤L) (hwb : b.width≤L) (hwp : p.width≤L) :
    (pairOK a b p).steps≤predicateBudget L := by
  have he := pointEq_steps a b L hwa hwb
  have ho := orientRun_resources a b p L hL ha hb hp hwa hwb hwp
  have hz := rawCompare_steps (orientRun a b p).result rawZero
  rw [rawZero_width] at hz
  have he' : (pointEq a b).steps≤2003*(8*L+12)^2 := he.trans (by gcongr <;> omega)
  have hz' : (rawCompare (orientRun a b p).result rawZero).steps≤1000*(8*L+12)^2 :=
    hz.trans (by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      omega)
  simp only [pairOK,predicateBudget]
  nlinarith

/-- A complete traversal. Two units pay for the list dispatch and Boolean
conjunction; the returned subroutine counts are actual recursive executions. -/
def allRun {α : Type*} (test : α → Run Bool) : List α → Run Bool
  | [] => ⟨true,1⟩
  | x::xs =>
    let a := test x
    let b := allRun test xs
    ⟨a.result && b.result,a.steps+b.steps+2⟩

theorem allRun_correct {α : Type*} (test : α → Run Bool) (xs : List α) :
    (allRun test xs).result=true ↔ ∀x∈xs,(test x).result=true := by
  induction xs with
  | nil => simp [allRun]
  | cons x xs ih => simp [allRun,ih]

theorem allRun_steps {α : Type*} (test : α → Run Bool) (xs : List α) (K : ℕ)
    (hk : ∀x∈xs,(test x).steps≤K) : (allRun test xs).steps≤xs.length*(K+2)+1 := by
  induction xs with
  | nil => simp [allRun]
  | cons x xs ih =>
    have h0 := hk x (by simp)
    have h1 := ih (fun y hy => hk y (by simp [hy]))
    simp only [allRun,List.length_cons]
    nlinarith

def rowCheck (old : List RawPoint) (p a : RawPoint) : Run Bool :=
  let e := pointEq p a
  let r := allRun (fun b => pairOK a b p) old
  ⟨!e.result && r.result,e.steps+r.steps+3⟩

def admissible (old : List RawPoint) (p : RawPoint) : Run Bool :=
  allRun (rowCheck old p) old

theorem admissible_correct (old : List RawPoint) (p : RawPoint)
    (ho : ∀a∈old,a.Valid) (hp : p.Valid) :
    (admissible old p).result = EffectiveInsertion.admissible (old.map RawPoint.decode).toFinset p.decode := by
  apply Bool.eq_iff_iff.mpr
  rw [EffectiveInsertion.admissible_iff]
  simp only [admissible,allRun_correct,rowCheck,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro h
    constructor
    · intro hh
      obtain ⟨a,ha,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
      have hf := (h a ha).1
      have ht := (pointEq_correct p a hp (ho a ha)).mpr he.symm
      simp [ht] at hf
    · intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact (pairOK_correct x y p (ho x hx) (ho y hy) hp).mp ((h x hx).2 y hy) hab
  · rintro ⟨hn,hpair⟩ a ha
    constructor
    · rw [Bool.eq_false_iff]
      intro ht
      have he := (pointEq_correct p a hp (ho a ha)).mp ht
      exact hn (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,he.symm⟩))
    · intro b hb
      apply (pairOK_correct a b p (ho a ha) (ho b hb) hp).mpr
      exact hpair a.decode (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
        b.decode (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩))

def admissibleBudget (N L : ℕ) : ℕ := (N+1)^2*(predicateBudget L+10)

theorem admissible_steps (old : List RawPoint) (p : RawPoint) (L : ℕ) (hL : 1≤L)
    (ho : ∀a∈old,a.Valid) (hp : p.Valid)
    (hwo : ∀a∈old,a.width≤L) (hwp : p.width≤L) :
    (admissible old p).steps≤admissibleBudget old.length L := by
  have hpairs (a : RawPoint) (ha : a∈old) := allRun_steps (fun b => pairOK a b p) old
    (predicateBudget L) (fun b hb => pairOK_steps a b p L hL (ho a ha) (ho b hb) hp (hwo a ha) (hwo b hb) hwp)
  have hrows : ∀a∈old,(rowCheck old p a).steps≤
      (old.length+1)*(predicateBudget L+5) := by
    intro a ha
    have he := pointEq_steps p a L hwp (hwo a ha)
    have he' : (pointEq p a).steps≤predicateBudget L := he.trans (by
      dsimp [predicateBudget]; gcongr <;> omega)
    have hr := hpairs a ha
    simp only [rowCheck]
    nlinarith
  have hh := allRun_steps (rowCheck old p) old _ hrows
  change (allRun (rowCheck old p) old).steps≤_
  apply hh.trans
  dsimp [admissibleBudget]
  nlinarith

#print axioms pointEq_correct
#print axioms pointEq_steps
#print axioms orientRun_valid
#print axioms orientRun_correct
#print axioms orientRun_resources
#print axioms pairOK_correct
#print axioms pairOK_steps
#print axioms allRun_correct
#print axioms allRun_steps
#print axioms admissible_correct
#print axioms admissible_steps
end Q4.Candidate.InsertionBit
