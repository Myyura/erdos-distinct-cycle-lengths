module
public import DistinctCycleLengths.StructureSecondThreshold

/-! The finite per-family opening statement is sufficient for Lemma 4.6.
Its complexity numbers are measured in the input row laws, before either
diagonal subsequence is chosen. -/
@[expose] public section
namespace DistinctCycleLengths.Structure
open Finset Filter MeasureTheory Mesh Exhaustion
open scoped Classical Topology
noncomputable section

def FiniteOpenings : Prop := ∀ κ : ℝ,0<κ → ∃ A D : ℝ,0≤A ∧ 0≤D ∧ ∀ F : Family,
  F.Blocks → (∀ i,(F.count i:ℝ)≤κ*(F.blockRank i:ℝ)^2) →
    ∃ rk rigid : RankInventory F,(∑ a,rk.mass a)≤D*F.rank ∧ (∑ a,rigid.mass a)≤D*F.rank ∧
      ∀ U : ℕ,4≤U → Nonempty (Opening rk rigid (U^2) U A)

theorem structure_of_finite_openings (localOpen : FiniteOpenings) : Structure46 := by
  apply structure_of_escaping
  intro κ R M kp S input
  obtain ⟨A,D,ap,dp,produce⟩ := localOpen κ kp
  have available (j : ℕ) := produce (S j) (input j).1 (input j).2.2.2.2.1
  choose rk rigid br bq opened using available
  apply second_threshold S rk rigid ap (fun j => (input j).2.2.2.2.2.2) (V:=D*R) _ opened
  intro j
  have bound := mul_le_mul_of_nonneg_left (input j).2.2.1 dp
  exact ⟨(br j).trans bound,(bq j).trans bound⟩

end
end DistinctCycleLengths.Structure
