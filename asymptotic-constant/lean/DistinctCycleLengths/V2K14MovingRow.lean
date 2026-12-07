module
public import DistinctCycleLengths.V2K14FixedRow

/-! The common spanning-tree representation also models moving affine rows.
Its length and mass scaling are absorbed in their rational input values. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Moving
open V2K14Fixed Finset MeasureTheory MetricFamily
open scoped ENNReal Classical

def rankMass (r : AffineRow) : ℚ := (33323/50000 : ℚ)*r.massNum/r.massDen*r.other.length

theorem family_rank (rs : List AffineRow) :
    (family rs).integratedRank = ((rs.map rankMass).sum : ℚ) := by
  change (∑ i : Fin rs.length, ((rs[i].edges+1-rs[i].vertices:ℕ):ℝ)*rs[i].law.real Set.univ) = _
  push_cast
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  rw [List.map_map, ← List.ofFn_getElem_eq_map rs (Rat.cast ∘ rankMass)]
  apply congrArg List.ofFn
  funext i
  let r := rs[i]
  have rk : r.edges+1-r.vertices = r.other.length := by rw [r.edges_eq]; dsimp only [AffineRow.vertices]; omega
  change ((r.edges+1-r.vertices:ℕ):ℝ)*r.law.real Set.univ = (rankMass r:ℝ)
  rw [rk,r.row_mass]
  simp [rankMass, AffineRow.weight, AffineRow.scale, mul_comm]

end DistinctCycleLengths.V2K14Moving
