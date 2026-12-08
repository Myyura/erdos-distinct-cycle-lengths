import Q4.Candidate.CompleteInput
import Mathlib.Data.List.FinRange

/-!
An executable verifier for arbitrary rational-coordinate inputs.  None of the
algorithms below uses classical choice.  The witness is an N by N Boolean table;
only its entries i < j matter, so every complete-graph edge is freely colored.
The verifier counts both orders of every crossing pair and compares with 2 k.

The later resource lemmas count the actual recursive scans and list accesses.
They do not assert a Turing-machine polynomial-time theorem.
-/
namespace Q4.Candidate.DecisionVerifier
open Q4.Candidate.ConvexSeparation
open Q4.Candidate.CompleteDrawing Q4.Candidate.CompleteInput
open scoped BigOperators

instance properCrossDecidable (a b c d : Point) : Decidable (ProperCross a b c d) :=
  inferInstanceAs (Decidable (orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0))

/-- A read-only, explicit list input; the threshold is a signed binary integer. -/
structure Input where
  points : List Point
  threshold : ℤ
  deriving Repr

abbrev Certificate := List (List Bool)

def coordinates (x : Input) : Fin x.points.length → Point := x.points.get

def tableColor (c : Certificate) (i j : ℕ) : Bool :=
  ((c[i]?).getD [])[j]?.getD false

def edgeColor {N : ℕ} (c : Certificate) (e : Inner N) : Bool :=
  tableColor c e.val.1.val e.val.2.val

def certificateShape (N : ℕ) (c : Certificate) : Bool :=
  decide (c.length = N) && c.all (fun row => decide (row.length = N))

def pairTest {N : ℕ} (p : Fin N → Point) (i j : Fin N) : Bool :=
  decide (i = j ∨ p i ≠ p j)

def tripleTest {N : ℕ} (p : Fin N → Point) (i j k : Fin N) : Bool :=
  decide (i = j ∨ i = k ∨ j = k ∨ orient (p i) (p j) (p k) ≠ 0)

def crossTest {N : ℕ} (p : Fin N → Point) (c : Certificate)
    (i j k l : Fin N) : ℕ :=
  if i < j ∧ k < l ∧ ProperCross (p i) (p j) (p k) (p l) ∧
      tableColor c i.val j.val = tableColor c k.val l.val then 1 else 0

/-- A structural loop with a declared result type, independent of `Finset.toList`.
It visits each index exactly once, in descending order. -/
def sumLoop : (N : ℕ) → (Fin N → ℕ) → ℕ
  | 0, _ => 0
  | N+1, f => sumLoop N (fun i => f i.castSucc) + f (Fin.last N)

def allLoop : (N : ℕ) → (Fin N → Bool) → Bool
  | 0, _ => true
  | N+1, f => allLoop N (fun i => f i.castSucc) && f (Fin.last N)

theorem sumLoop_eq_sum (N : ℕ) (f : Fin N → ℕ) : sumLoop N f = ∑i, f i := by
  induction N with
  | zero => simp [sumLoop]
  | succ N ih => simp [sumLoop, ih, Fin.sum_univ_castSucc]

theorem allLoop_eq_true (N : ℕ) (f : Fin N → Bool) :
    allLoop N f = true ↔ ∀i, f i = true := by
  induction N with
  | zero => simp [allLoop]
  | succ N ih =>
    simp only [allLoop, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,hLast⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hLast
      · exact h j
    · intro h
      exact ⟨fun i => h i.castSucc,h (Fin.last N)⟩

def legalCheck {N : ℕ} (p : Fin N → Point) : Bool :=
  allLoop N (fun i => allLoop N (pairTest p i)) &&
  allLoop N (fun i => allLoop N (fun j => allLoop N (tripleTest p i j)))

def doubledCount {N : ℕ} (p : Fin N → Point) (c : Certificate) : ℕ :=
  sumLoop N (fun i => sumLoop N (fun j =>
    sumLoop N (fun k => sumLoop N (crossTest p c i j k))))

def verify (x : Input) (c : Certificate) : Bool :=
  certificateShape x.points.length c && legalCheck (coordinates x) &&
    decide ((doubledCount (coordinates x) c : ℤ) ≤ 2*x.threshold)

/-- The legal-input predicate is the original one on all listed points. -/
def Legal {N : ℕ} (p : Fin N → Point) : Prop :=
  Function.Injective p ∧ GeneralPosition (Finset.univ.image p)

theorem legalCheck_correct {N : ℕ} (p : Fin N → Point) :
    legalCheck p = true ↔ Legal p := by
  simp only [legalCheck, Bool.and_eq_true, allLoop_eq_true, pairTest, tripleTest,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hd,hg⟩
    have hinj : Function.Injective p := by
      intro i j hij
      rcases hd i j with h|h
      · exact h
      · exact (h hij).elim
    refine ⟨hinj,?_⟩
    rintro a ha b hb c hc hab hac hbc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    rcases hg i j k with h|h|h|h
    · exact (hab (congrArg p h)).elim
    · exact (hac (congrArg p h)).elim
    · exact (hbc (congrArg p h)).elim
    · exact h
  · rintro ⟨hinj,hg⟩
    constructor
    · intro i j
      by_cases h : i=j
      · exact Or.inl h
      · exact Or.inr (fun hij => h (hinj hij))
    · intro i j k
      by_cases hij : i=j
      · exact Or.inl hij
      by_cases hik : i=k
      · exact Or.inr (Or.inl hik)
      by_cases hjk : j=k
      · exact Or.inr (Or.inr (Or.inl hjk))
      exact Or.inr (Or.inr (Or.inr (hg _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
        _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
        (fun h => hij (hinj h)) (fun h => hik (hinj h)) (fun h => hjk (hinj h)))))

/-- A finite sum over complete-graph edges is a filtered square loop. -/
theorem edge_sum {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin N × Fin N → M) :
    (∑e : Inner N, f e.val) = ∑i,∑j, if i<j then f (i,j) else 0 := by
  rw [←Fintype.sum_prod_type (f := fun z : Fin N × Fin N => if z.1<z.2 then f z else 0), ←Finset.sum_filter]
  symm
  apply Finset.sum_subtype
  intro x
  simp

/-- Exact semantic bridge to the existing complete-geometric-graph energy.
It holds for every coordinate list, even before general-position validation. -/
theorem doubledCount_eq_energy {N : ℕ} (p : Fin N → Point) (c : Certificate) :
    (doubledCount p c : ℝ) = 2*plainEnergy p (edgeColor c) := by
  rw [plainEnergy_double_sum]
  simp only [doubledCount, sumLoop_eq_sum]
  push_cast
  have hinner (e : Inner N) :
      (∑f : Inner N, plainWeight p (edgeColor c) e f) =
        ∑k,∑l, if k<l then
          (if ProperCross (p e.val.1) (p e.val.2) (p k) (p l) ∧
            tableColor c e.val.1.val e.val.2.val = tableColor c k.val l.val then (1:ℝ) else 0)
          else 0 := by
    rw [←edge_sum (fun z => if ProperCross (p e.val.1) (p e.val.2) (p z.1) (p z.2) ∧
      tableColor c e.val.1.val e.val.2.val = tableColor c z.1.val z.2.val then (1:ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro f _
    unfold plainWeight plainCross edgeColor
    split_ifs <;> rfl
  simp_rw [hinner]
  rw [edge_sum (fun z : Fin N × Fin N => ∑k,∑l, if k<l then
    (if ProperCross (p z.1) (p z.2) (p k) (p l) ∧
      tableColor c z.1.val z.2.val = tableColor c k.val l.val then (1:ℝ) else 0) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i<j
  · simp only [hij,ite_true]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : k<l <;> simp [crossTest,hij,hkl]
  · simp [crossTest,hij]

theorem threshold_correct {N : ℕ} (p : Fin N → Point) (c : Certificate) (k : ℤ) :
    (doubledCount p c : ℤ) ≤ 2*k ↔ plainEnergy p (edgeColor c) ≤ (k:ℝ) := by
  have hh := doubledCount_eq_energy p c
  have hc : (doubledCount p c : ℤ) ≤ 2*k ↔ (doubledCount p c : ℝ) ≤ 2*(k:ℝ) := by
    norm_cast
  rw [hc,hh]
  constructor <;> intro h <;> linarith

/-- An explicit complete certificate for any free edge coloring. -/
def encodeColor {N : ℕ} (chi : Inner N → Bool) : Certificate :=
  List.ofFn (fun i : Fin N => List.ofFn (fun j : Fin N =>
    if h : i<j then chi ⟨(i,j),h⟩ else false))

theorem certificateShape_encodeColor {N : ℕ} (chi : Inner N → Bool) :
    certificateShape N (encodeColor chi) = true := by
  simp [certificateShape,encodeColor,List.all_eq_true]

theorem edgeColor_encodeColor {N : ℕ} (chi : Inner N → Bool) :
    edgeColor (encodeColor chi) = chi := by
  funext e
  simp [edgeColor,tableColor,encodeColor,e.val.1.isLt,e.val.2.isLt,e.property]

theorem verify_correct (x : Input) (c : Certificate) :
    verify x c = true ↔ certificateShape x.points.length c = true ∧
      Legal (coordinates x) ∧ plainEnergy (coordinates x) (edgeColor c) ≤ (x.threshold:ℝ) := by
  simp only [verify,Bool.and_eq_true,legalCheck_correct,decide_eq_true_eq,threshold_correct]
  tauto

/-- Acceptance has precisely the freely colored Q4 threshold semantics,
for every explicit rational-coordinate input, not just reduction outputs. -/
theorem accepts_iff (x : Input) :
    (∃c : Certificate, verify x c = true) ↔
      Legal (coordinates x) ∧
        ∃chi : Inner x.points.length → Bool, plainEnergy (coordinates x) chi ≤ (x.threshold:ℝ) := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨_,hl,he⟩ := (verify_correct x c).mp hc
    exact ⟨hl,edgeColor c,he⟩
  · rintro ⟨hl,chi,he⟩
    refine ⟨encodeColor chi,(verify_correct x _).mpr ⟨certificateShape_encodeColor chi,hl,?_⟩⟩
    simpa only [edgeColor_encodeColor] using he

end Q4.Candidate.DecisionVerifier

#print axioms Q4.Candidate.DecisionVerifier.legalCheck_correct
#print axioms Q4.Candidate.DecisionVerifier.doubledCount_eq_energy
#print axioms Q4.Candidate.DecisionVerifier.accepts_iff
