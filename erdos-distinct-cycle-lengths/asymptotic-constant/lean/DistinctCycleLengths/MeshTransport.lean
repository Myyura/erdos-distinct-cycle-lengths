module

public import DistinctCycleLengths.MeshCatalog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A collection of labelled samples may contain the same column many
times. Aggregate by column to get one vector in the actual finite LP. -/

public section

namespace DistinctCycleLengths.Mesh

open Finset
open scoped BigOperators

noncomputable section

theorem pushforward_sum {S I : Type*} [Fintype S] [Fintype I] [DecidableEq I]
    (sample : S → I) (mass : S → ℝ) (c : I → ℝ) :
    (∑ i, c i * ∑ a : S with sample a = i, mass a) = ∑ a : S, c (sample a) * mass a := by
  simp_rw [mul_sum]
  calc
    _ = ∑ i : I, ∑ a : S with sample a = i, c (sample a) * mass a := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]
    _ = _ := sum_fiberwise univ sample (fun a => c (sample a) * mass a)

/-- Every finite nonnegative collection of samples respecting each slot
gives a lower bound on the value of the actual labelled block program. -/
theorem meshValue_ge_samples {k : ℕ} {S : Type*} [Fintype S]
    (sample : S → MeshBlock k) (mass : S → ℝ) (hm : ∀ a, 0 ≤ mass a)
    (cap : ∀ j, (∑ a : S, (multiplicity (sample a) j : ℝ) * mass a) ≤ 1) :
    (∑ a : S, (2 * (blockRank (sample a) : ℝ) / k - (blockEdges (sample a) : ℝ) / (k : ℝ)^2) *
      mass a) ≤ meshValue k := by
  classical
  let y (i : MeshBlock k) := ∑ a : S with sample a = i, mass a
  have hy : y ∈ feasible multiplicity := by
    refine ⟨fun i => sum_nonneg fun a _ => hm a, fun j => ?_⟩
    exact (pushforward_sum sample mass (fun i => (multiplicity i j : ℝ))).le.trans (cap j)
  obtain ⟨best, hbest, hb⟩ := exists_maximizer (@multiplicity k) catalogue_uses_slot
    blockRank blockEdges k
  have hM : objective blockRank blockEdges k best ≤ meshValue k := by
    change _ ≤ sSup _
    exact le_csSup ⟨objective blockRank blockEdges k best, by
      rintro _ ⟨z, hz, rfl⟩; exact hb z hz⟩ ⟨best,hbest,rfl⟩
  rw [← pushforward_sum sample mass (fun i =>
    2 * (blockRank i : ℝ) / k - (blockEdges i : ℝ) / (k : ℝ)^2)]
  exact (hb y hy).trans hM

end
end DistinctCycleLengths.Mesh
