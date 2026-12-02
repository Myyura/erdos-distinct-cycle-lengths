module

public import DistinctCycleLengths.MeshTable
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Compactness and attainment for the finite length-capacity program. -/

public section

namespace DistinctCycleLengths.Mesh

open Filter
open scoped Topology BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {N : ℕ}

theorem feasible_coord_le_one {ν : ι → Fin N → ℕ} {y : ι → ℝ}
    (hy : y ∈ feasible ν) (i : ι) {j : Fin N} (hij : 0 < ν i j) : y i ≤ 1 := by
  classical
  have h1 : (1 : ℝ) ≤ (ν i j : ℝ) := by exact_mod_cast hij
  calc
    y i ≤ (ν i j : ℝ) * y i := le_mul_of_one_le_left (hy.1 i) h1
    _ ≤ slotLoad ν y j := Finset.single_le_sum
      (f := fun b => (ν b j : ℝ) * y b)
      (fun b _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 b)) (Finset.mem_univ i)
    _ ≤ 1 := hy.2 j

/-- Every cyclic block uses a slot. This suffices for existence of a real optimizer. -/
theorem exists_supported_maximizer (keep : ι → Prop) (ν : ι → Fin N → ℕ) (usesSlot : ∀ i, ∃ j, 0 < ν i j)
    (rank edges : ι → ℕ) (k : ℝ) :
    ∃ y ∈ feasible ν, (∀ i, ¬keep i → y i=0) ∧ ∀ z ∈ feasible ν, (∀ i, ¬keep i → z i=0) → objective rank edges k z ≤ objective rank edges k y := by
  have closed : IsClosed (feasible ν) := by
    have hpos : IsClosed (⋂ i : ι, {y : ι → ℝ | 0 ≤ y i}) :=
      isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hcap : IsClosed (⋂ j : Fin N, {y : ι → ℝ | slotLoad ν y j ≤ 1}) :=
      isClosed_iInter (fun j => isClosed_le
        (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
        continuous_const)
    simpa [feasible, Set.ofPred_and, Set.ofPred_forall] using hpos.inter hcap
  have compact : IsCompact (feasible ν) := by
    apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := (1 : ι → ℝ))).of_isClosed_subset closed
    intro y hy
    refine ⟨hy.1, fun i => ?_⟩
    obtain ⟨j, hj⟩ := usesSlot i
    exact feasible_coord_le_one hy i hj
  have hz : (0 : ι → ℝ) ∈ feasible ν := by simp [feasible, slotLoad]
  have hc : Continuous (objective rank edges k) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  let support : Set (ι → ℝ) := ⋂ i, ⋂ (_ : ¬keep i), {y | y i=0}
  have closedSupport : IsClosed support :=
    isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  have present (y : ι → ℝ) : y ∈ support ↔ ∀ i, ¬keep i → y i=0 := by simp [support]
  obtain ⟨y,hy,hm⟩ := (compact.inter_right closedSupport).exists_isMaxOn
    ⟨0,hz,(present 0).mpr (by simp)⟩ hc.continuousOn
  exact ⟨y,hy.1,(present y).mp hy.2,fun z hz h => isMaxOn_iff.mp hm z ⟨hz,(present z).mpr h⟩⟩

theorem exists_maximizer (ν : ι → Fin N → ℕ) (usesSlot : ∀ i, ∃ j, 0 < ν i j)
    (rank edges : ι → ℕ) (k : ℝ) :
    ∃ y ∈ feasible ν, ∀ z ∈ feasible ν, objective rank edges k z ≤ objective rank edges k y := by
  obtain ⟨y,hy,_,maximal⟩ := exists_supported_maximizer (fun _ => True) ν usesSlot rank edges k
  exact ⟨y,hy,fun z hz => maximal z hz (by simp)⟩

/-- Completing the square in the objective of the packing inequality. -/
theorem profit_le_ratio (s t k : ℝ) (ht : 0 < t) (hk : 0 < k) :
    2 * s / k - t / k ^ 2 ≤ s ^ 2 / t := by
  field_simp
  nlinarith [sq_nonneg (k * s - t)]


end
end DistinctCycleLengths.Mesh
