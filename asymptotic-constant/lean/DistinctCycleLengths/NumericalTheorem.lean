module
public import DistinctCycleLengths.PackingMeshBound
public import DistinctCycleLengths.SubdivisionPacking

/-! The universal metric packing theorem and its consequences for the sharp
coefficient and for each finite mesh program. -/
@[expose] public section
namespace DistinctCycleLengths

/-- Lemma 5.1. -/
theorem lemma_5_1 : MetricPackingBound :=
  metricPacking_of_criterion PackingGeom.packingCriterion

/-- Theorem 1.4. The five graph templates and the weighted spanning-tree bound. -/
theorem theorem_1_4 : Paper.numericalBounds :=
  Certificate.numericalBounds_of_metricPacking lemma_5_1

theorem meshValue_le_sharp {k : ℕ} (hk : 0 < k) : Mesh.meshValue k ≤ sharpCoefficient^2 :=
  meshValue_le_of_criterion PackingGeom.packingCriterion hk

/-- The lower mesh-gap estimate in Theorem 1.3. -/
theorem meshGap_lower {k : ℕ} (hk : 0 < k) :
    1/(2*(k:ℝ)) - 1/(16*(k:ℝ)^2) ≤ Paper.meshGap k :=
  meshGap_lower_of_packing hk (meshValue_le_sharp (by omega))

end DistinctCycleLengths
