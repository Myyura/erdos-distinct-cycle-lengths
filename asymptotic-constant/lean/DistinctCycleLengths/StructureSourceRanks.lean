module
public import DistinctCycleLengths.ExhaustionInterfaces
public import DistinctCycleLengths.StructureThresholds

/-! The first rank cutoff of Lemma 4.6, applied to the original source
laws. Every saved row is the original cyclic block with its original
length distribution. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory MetricFamily Mesh Mesh.Poisson Exhaustion Stations
open scoped Classical Topology
noncomputable section

def rankMass (F : Family) (t : ℕ) := ∑ i,if F.blockRank i=t then typeRank F.model i else 0

def rankLabels (F : Family) (j : ℕ) := univ.filter (fun i => F.blockRank i<j)

theorem histogram (F : Family) (T : Finset ℕ) :
    ∑ t∈T,rankMass F t = ∑ i,if F.blockRank i∈T then typeRank F.model i else 0 := by
  unfold rankMass
  rw [sum_comm]
  simp

theorem rank_hist_bounded (F : Family) (j : ℕ) :
    0≤rankMass F j ∧ (∑ t∈range j,rankMass F t) ≤ F.rank := by
  constructor
  · apply sum_nonneg; intro i _; split <;> first | positivity | exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  · rw [histogram]
    apply sum_le_sum
    intro i _
    split <;> first | rfl | exact mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

def savedBlocks (F : Family) (b : F.Blocks) (j : ℕ) : Decorated where
  carrier := F.pick (rankLabels F j)
  data := ⟨fun i => .background ((F.pick_blocks b _ ) i)⟩

theorem saved_rank_tail (F : Family) (j h : ℕ) :
    rankTail (F.pick (rankLabels F j)).model h = ∑ t∈Ico (h+1) j,rankMass F t := by
  let S := rankLabels F j
  let e := (Fintype.equivFin ↥S).symm
  let f (i : Fin F.size) := if h<F.blockRank i then typeRank F.model i else 0
  rw [histogram,rankTail,sum_filter]
  change (∑ i,f (e i).val) = _
  rw [e.sum_comp (fun i => f i.val),sum_coe_sort S f]
  unfold S rankLabels
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases up : F.blockRank i < j <;> by_cases low : h < F.blockRank i <;>
    simp [up,low,f,show h+1≤F.blockRank i ↔ h<F.blockRank i from Iff.rfl]

theorem background_tails (F : Family) (b : F.Blocks) (j h : ℕ) :
    (savedBlocks F b j).data.stationTail h=0 ∧
    (savedBlocks F b j).data.backgroundTail h = profitCostTail (F.pick (rankLabels F j)).model h := by
  constructor
  · simp [savedBlocks,Decoration.stationTail,Row.rankTail]
  · unfold Decoration.backgroundTail profitCostTail
    rw [sum_filter]; rfl

theorem background_tail_antitone (F : Family) {i j : ℕ} (le : i≤j) :
    profitCostTail F.model j ≤ profitCostTail F.model i := by
  unfold profitCostTail
  apply sum_le_sum_of_subset_of_nonneg
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,le.trans_lt (mem_filter.mp ha).2⟩
  · intro a _ _
    apply integral_nonneg_of_ae
    filter_upwards [ae_mono Measure.restrict_le_self (F.adm a).2.2.1] with x hx
    exact sum_nonneg fun e _ => (hx e).le

theorem large_multiplicity (F : Family) (j : ℕ) :
    (j:ℝ)*(∑ i ∈ univ \ rankLabels F j,(F.model.law i).real Set.univ) ≤ F.rank := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=univ \ rankLabels F j) (f:=typeRank F.model)
    (subset_univ _) (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))
  apply sum_le_sum
  intro i hi
  have lower : j ≤ F.blockRank i := by simpa [rankLabels] using (mem_sdiff.mp hi).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lower) measureReal_nonneg

end
end DistinctCycleLengths.Structure
