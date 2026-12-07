module
public import DistinctCycleLengths.V2TailRow
public import DistinctCycleLengths.V2LargeGirth
public import DistinctCycleLengths.PaperCoverageBlockLaws

/-! Splitting a metric family into its actual cyclic blocks, and restricting
each block law to the metrics of nonnegative profit. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Finset MeasureTheory Filter Set
open MetricFamily Mesh Mesh.Cutoff Mesh.Poisson TwoTrees
open scoped Classical ENNReal
noncomputable section

/-- Cycle rank bound on the cyclic blocks of a labelled graph. -/
def BlockRankAtMost {m n : ℕ} (G : Mesh.Edges m n) (B : ℕ) : Prop :=
  ∀ p ∈ allBlocks G, pieceRank G p ≤ B

namespace BlockTruncation

variable {I : Type} (F : MetricFamily I)

def r (i : I) : ℝ := ((F.edges i+1-F.vertices i:ℕ):ℝ)
def keep (i : I) : Set (Fin (F.edges i) → ℝ) := {x | lengthOn univ x ≤ 2*r F i}
theorem measurable_keep (i : I) : MeasurableSet (keep F i) :=
  measurableSet_le (measurable_lengthOn _) measurable_const

def prune : MetricFamily I := {F with law := fun i => (F.law i).restrict (keep F i)}

theorem admissible (adm : F.Admissible) : (prune F).Admissible := by
  intro i
  have := (adm i).1
  exact ⟨inferInstanceAs (IsFiniteMeasure ((F.law i).restrict (keep F i))), (adm i).2.1,
    ae_mono Measure.restrict_le_self (adm i).2.2.1,(adm i).2.2.2.integrableOn⟩

variable [Fintype I]

theorem capacity (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume) {B : ℕ}
    (br : ∀ i, F.edges i+1-F.vertices i ≤ B) :
    (prune F).cycleMeasure ≤ volume.restrict (Iic (2*(B:ℝ))) := by
  have weak : (prune F).cycleMeasure ≤ F.cycleMeasure :=
    sum_le_sum fun i _ => sum_le_sum fun C _ => Measure.map_mono Measure.restrict_le_self (measurable_lengthOn C)
  have support : ∀ᵐ t ∂(prune F).cycleMeasure, t ∈ Iic (2*(B:ℝ)) := by
    change ∀ᵐ t ∂(∑ i, ∑ C ∈ Mesh.cycles (F.graph i), ((F.law i).restrict (keep F i)).map (lengthOn C)), _
    rw [ae_finsetSum_measure_iff]
    intro i _
    rw [ae_finsetSum_measure_iff]
    intro C _
    apply (ae_map_iff (measurable_lengthOn C).aemeasurable measurableSet_Iic).mpr
    filter_upwards [ae_restrict_mem (μ := F.law i) (measurable_keep F i),
      ae_mono (Measure.restrict_le_self (s := keep F i)) (adm i).2.2.1] with x hx hp
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun e _ _ => (hp e).le)).trans
    exact (show lengthOn univ x ≤ 2*r F i from hx).trans
      (mul_le_mul_of_nonneg_left (by unfold r; exact_mod_cast br i) (by norm_num))
  rw [← Measure.restrict_eq_self_of_ae_mem support]
  exact Measure.restrict_mono (Set.Subset.rfl) (weak.trans cap)

omit [Fintype I] in
private theorem profit_integral (adm : F.Admissible) (i : I) :
    ∫ x, (2*r F i-lengthOn univ x) ∂F.law i = 2*typeRank F i - typeCost F i := by
  have := (adm i).1
  rw [integral_sub (integrable_const _) (adm i).2.2.2,integral_const,smul_eq_mul]
  unfold typeRank typeCost r
  ring

theorem profit (adm : F.Admissible) :
    2*F.integratedRank-F.integratedCost ≤ 2*(prune F).integratedRank-(prune F).integratedCost := by
  change 2*(∑ i, typeRank F i)-(∑ i,typeCost F i) ≤
    2*(∑ i,typeRank (prune F) i)-(∑ i,typeCost (prune F) i)
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← profit_integral F adm i,← profit_integral (prune F) (admissible F adm) i]
  change _ ≤ ∫ x in keep F i, 2*r F i - lengthOn univ x ∂F.law i
  have := (adm i).1
  have he := integral_add_compl (measurable_keep F i) ((integrable_const (2*r F i)).sub (adm i).2.2.2)
  have neg : (∫ x in (keep F i)ᶜ, 2*r F i - lengthOn univ x ∂F.law i) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := F.law i) (measurable_keep F i).compl] with x hx
    exact sub_nonpos.mpr (le_of_not_ge (show ¬ lengthOn univ x ≤ 2*r F i from hx))
  simp only [Pi.sub_apply] at he
  linarith

end BlockTruncation

theorem TailSeed.finite_gap {B : ℕ} (H : TailSeed B) {I : Type} [Fintype I]
    (F : MetricFamily I) (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume)
    (bounded : ∀ i, BlockRankAtMost (F.graph i) B) :
    2*F.integratedRank-F.integratedCost ≤ sharpCoefficient^2 - H.gain := by
  let pieces (i : I) := blockLaws (F.graph i) (F.law i)
  let P := assembleFamily pieces
  have info (i : I) := @blockLaws_budgets _ _ (F.graph i) (F.law i) (adm i).1
      (adm i).2.2.1 (adm i).2.2.2
  have pAdm : P.Admissible := fun ⟨i,p⟩ => (info i).1 p
  have pCap : P.cycleMeasure ≤ volume := by
    rw [show P.cycleMeasure = _ from assemble_cycles pieces]
    exact (sum_le_sum (fun i _ => (info i).2.2.2)).trans cap
  have pCost : P.integratedCost ≤ F.integratedCost := by
    rw [show P.integratedCost = _ from assemble_cost pieces]
    exact sum_le_sum (fun i _ => (info i).2.2.1)
  have pRank : F.integratedRank ≤ P.integratedRank := by
    rw [show P.integratedRank = _ from assemble_rank pieces]
    apply sum_le_sum
    intro i _
    rw [(info i).2.1]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    have v := vertices_pos F adm i
    let x : Fin (F.vertices i) := ⟨0,v⟩
    have : Nonempty (Components (F.graph i)) := ⟨cl _ x⟩
    have : Finite (Components (F.graph i)) := by unfold Components; infer_instance
    have h := Nat.card_pos (α := Components (F.graph i))
    unfold eulerRank
    exact_mod_cast (by omega : F.edges i+1-F.vertices i ≤ F.edges i+Nat.card (Components (F.graph i))-F.vertices i)
  have rankBound : ∀ j, P.edges j+1-P.vertices j ≤ B := fun ⟨i,p⟩ => bounded i p.val p.property
  let Q := BlockTruncation.prune P
  have qAdm := BlockTruncation.admissible P pAdm
  have inc := BlockTruncation.profit P pAdm
  have qCap := BlockTruncation.capacity P pAdm pCap rankBound
  have joined : (Q.join H.tailFamily).Admissible := by
    rintro (j|j)
    · exact qAdm j
    · exact H.admissible j
  obtain ⟨jr,jm,jc⟩ := Q.join_budgets H.tailFamily
  have joinCap : (Q.join H.tailFamily).cycleMeasure ≤ volume := by
    rw [jc]
    apply (add_le_add qCap H.capacity).trans_eq
    simpa only [compl_Iic] using (volume : Measure ℝ).restrict_add_restrict_compl
      (measurableSet_Iic (a := 2*(B:ℝ)))
  have pf := packing_profit_le (finite_packing_achieves _ joined joinCap)
  rw [jr,jm] at pf
  change 2*P.integratedRank-P.integratedCost ≤ 2*Q.integratedRank-Q.integratedCost at inc
  linarith only [pCost,pRank,inc,pf,H.profit]

theorem TailSeed.countable_gap {B : ℕ} (H : TailSeed B) {I : Type} [Countable I]
    (F : MetricFamily I) (adm : F.Admissible) (cap : Measure.sum (typeCycles F) ≤ volume)
    {R M : ℝ} (rank : HasSum (typeRank F) R) (cost : HasSum (typeCost F) M)
    (bounded : ∀ i, BlockRankAtMost (F.graph i) B) : 2*R-M ≤ sharpCoefficient^2-H.gain := by
  apply le_of_tendsto' ((rank.const_mul 2).sub cost)
  intro s
  have h := H.finite_gap (finitePart F s) (fun i => adm i.val)
    ((Mesh.Cutoff.finitePart_cycle_le F s).trans cap) (fun i => bounded i.val)
  change 2*(∑ i : ↥s,typeRank F i.val)-(∑ i : ↥s,typeCost F i.val) ≤ _ at h
  simpa only [sum_coe_sort] using h

/-- Fix one graph for each B. Its tail row supplies the same positive gain
in the bounded-rank gap and in the cycle-price tail inequality. -/
def tailSeed (B : ℕ) (hB : 1 ≤ B) : TailSeed B :=
  Classical.choice (show Nonempty (TailSeed B) by
    obtain ⟨m,n,G,c,p,d,g⟩ := LargeGirth.tail_seed B hB
    exact ⟨⟨m,n,G,c,p,d,g⟩⟩)

def blockGap (B : ℕ) (hB : 1 ≤ B) : ℝ := (tailSeed B hB).gain

/-- Theorem 5.5. Irrespective of the number of distinct graph types, bounding
the rank of every cyclic block creates a strict uniform profit gap. -/
theorem theorem_5_5 (B : ℕ) (hB : 1 ≤ B) :
    0 < blockGap B hB ∧ ∀ {I : Type} [Countable I] (F : MetricFamily I), F.Admissible →
    Measure.sum (typeCycles F) ≤ volume → ∀ {R M : ℝ}, HasSum (typeRank F) R →
    HasSum (typeCost F) M → (∀ i, BlockRankAtMost (F.graph i) B) →
    2*R-M ≤ sharpCoefficient^2-blockGap B hB := by
  refine ⟨(tailSeed B hB).gain_pos,?_⟩
  intro I _ F adm cap R M rank cost bounded
  exact (tailSeed B hB).countable_gap F adm cap rank cost bounded

/-- Corollary 5.7. Every cycle price has at least the same explicit gain
beyond 2B. -/
theorem corollary_5_7 (B : ℕ) (hB : 1 ≤ B) {p : ℝ → ℝ} (price : IsCyclePrice p) :
    blockGap B hB ≤ ∫ t in Ioi (2*(B:ℝ)), p t := (tailSeed B hB).price_tail price

end
end DistinctCycleLengths.V2
