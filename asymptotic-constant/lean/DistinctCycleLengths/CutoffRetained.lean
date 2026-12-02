module

public import DistinctCycleLengths.CutoffStages
public import DistinctCycleLengths.CutoffOutcomeCapacity

/-! The final retained-law kernel for the adaptive cutoff. Measurability
follows from finite unions of membership events and linear profit tests. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily BlockSplit
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {c : ℝ} (rule : BalancedRule G c) (k : ℕ)
    (T dt : ℕ → ℝ) (hn : 0<n)

private theorem set_const {α : Type*} [MeasurableSpace α] (p : Prop) : MeasurableSet (fun _ : α => p) := by
  by_cases h : p
  · have eq : (fun _ : α => p) = Set.univ := Set.ext fun _ => (show p ↔ True from iff_true_intro h)
    exact eq ▸ MeasurableSet.univ
  · have eq : (fun _ : α => p) = (∅ : Set α) := Set.ext fun _ => (show p ↔ False from iff_false_intro h)
    exact eq ▸ MeasurableSet.empty

private theorem measurable_gather (P : (Fin m → ℝ) → Finset (Piece G)) (f : (Fin m → ℝ) → Piece G → Finset (Piece G))
    (pm : ∀ p, MeasurableSet {w | p ∈ P w}) (fm : ∀ a p, MeasurableSet {w | p ∈ f w a}) (p : Piece G) :
    MeasurableSet {w | p ∈ (P w).biUnion (f w)} := by
  have eq : {w | p ∈ (P w).biUnion (f w)} = ⋃ a : Piece G, {w | a ∈ P w} ∩ {w | p ∈ f w a} := by
    ext w; simp
  rw [eq]; exact MeasurableSet.iUnion fun a => (pm a).inter (fm a p)

theorem measurable_stage (i : ℕ) (h : History m i) (p : Piece G) :
    MeasurableSet {w | p ∈ stageState G rule k T hn w i h} := by
  induction i generalizing p with
  | zero => exact measurable_create G p _ _ _ _
  | succ i ih =>
    let P (w) := stageState G rule k T hn w i (Fin.tail h)
    have stage (p) : MeasurableSet {w | p ∈ prepare G rule k T w i (P w)} := by
      by_cases e : i=0
      · simpa only [prepare,e,ite_true] using ih (Fin.tail h) p
      · simp only [prepare,e,ite_false,intervalStart]
        apply measurable_gather G P _ (ih (Fin.tail h)) _ p
        intro a b
        by_cases ha : active G k a
        · simp only [intervalChild,ha,ite_true,live,mem_filter,Set.ofPred_and]
          exact (set_const (α:=Fin m → ℝ) _).inter (measurableSet_le measurable_const (measurable_profit G b))
        · simp only [intervalChild,ha,ite_false]; exact set_const _
    apply measurable_gather G _ _ stage _ p
    intro a b
    by_cases ha : active G k a
    · simpa only [child,ha,ite_true] using measurable_create G b (surviving G a (h 0)) (verts G a) _ _
    · simp only [child,ha,ite_false]; exact set_const _

def stageWeight (i : ℕ) (w : Fin m → ℝ) (p : Piece G) :=
  ∑ h : History m i, if p ∈ frozen G k (stageState G rule k T hn w i h) then clockLaw dt w i h else 0

theorem measurable_stageWeight (i : ℕ) (p : Piece G) :
    Measurable (fun w => stageWeight G rule k T dt hn i w p) := by
  apply Finset.measurable_fun_sum
  intro h _
  apply Measurable.ite _ (measurable_clockLaw dt i h) measurable_const
  simp only [frozen,mem_filter,Set.ofPred_and]
  exact (measurable_stage G rule k T hn i h p).inter (set_const _)

theorem stage_rowsum (i : ℕ) (w : Fin m → ℝ) (f : Piece G → ℝ) :
    ∑ p, stageWeight G rule k T dt hn i w p*f p =
      expectAt dt w (fun h => ∑ p ∈ frozen G k (stageState G rule k T hn w i h),f p) := by
  unfold stageWeight expectAt
  simp_rw [sum_mul,mul_sum]; rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter]; simp

variable (dp : ∀ i, 0 ≤ dt i)
def stageOutcome (i : ℕ) : Outcome G k where
  weight := stageWeight G rule k T dt hn i
  measurable := measurable_stageWeight G rule k T dt hn i
  bounds := by
    intro w wp p
    have nn := clockLaw_nonneg dt w dp wp i
    constructor
    · apply sum_nonneg; intro h _; split <;> simp [nn]
    · apply le_trans _ (expectAt_const dt w i 1).le
      apply sum_le_sum; intro h _; split <;> simp [nn]
  zero := by intro p hp w; simp [stageWeight,frozen,hp]

theorem stage_conservative (cn : 0 ≤ c) (hk : 2 ≤ k) (tp : ∀ i, 0<T i) (i : ℕ) :
    Outcome.Conservative G (stageOutcome G rule k T dt hn dp i) := by
  intro w wp C ne
  let S := Outcome.containing (k:=k) G C
  change (∑ a ∈ S, stageWeight G rule k T dt hn i w a.val) ≤ 1
  unfold stageWeight
  rw [sum_comm]
  apply le_trans _ (show (∑ h : History m i,clockLaw dt w i h) = 1 by simpa [expectAt] using expectAt_const dt w i 1).le
  apply sum_le_sum
  intro h _
  let P := stageState G rule k T hn w i h
  let L := S.filter (fun a => a.val ∈ frozen G k P)
  have card : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra eq
    obtain ⟨hca,hpa⟩ := mem_filter.mp ha
    obtain ⟨hcb,hpb⟩ := mem_filter.mp hb
    have separate := (valid_stage G rule k T hn w cn hk tp wp i h).1
    have dis := separate a.val (mem_filter.mp hpa).1 b.val (mem_filter.mp hpb).1 (fun e => eq (Subtype.ext e))
    obtain ⟨e,he⟩ := ne
    exact disjoint_left.mp dis ((mem_filter.mp hca).2 he) ((mem_filter.mp hcb).2 he)
  rw [← sum_filter]
  change (∑ _ ∈ L,clockLaw dt w i h) ≤ _
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (clockLaw_nonneg dt w dp wp i h) (by exact_mod_cast card)

end
end DistinctCycleLengths.Mesh.Cutoff
