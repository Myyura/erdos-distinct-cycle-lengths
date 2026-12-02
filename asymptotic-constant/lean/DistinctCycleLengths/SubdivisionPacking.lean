module
public import DistinctCycleLengths.PackingCriteria
public import DistinctCycleLengths.PackingGeomSelection
public import DistinctCycleLengths.PaperStatements

/-! Subdivision packing, seed propagation and the finite-graph formula for the limit. -/
@[expose] public section
namespace DistinctCycleLengths

theorem PackingGeom.packingCriterion : PackingGeom.PackingCriterion := by
  intro I _ _ m n G u hc hu hs
  exact PackingGeom.selections_of_smoothed m n G u hu hc hs

/-- Theorem 1.1. The normalized surplus converges to the supremum of the
rank divided by the square root of edge count over finite connected seeds. -/
theorem theorem_1_1 : Paper.limitFormula :=
  limit_of_propagation (PackingGeom.seedPropagation_of_criterion PackingGeom.packingCriterion)

end DistinctCycleLengths
