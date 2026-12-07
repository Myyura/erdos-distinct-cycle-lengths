module
public import DistinctCycleLengths.V2FamilyUnion
public import DistinctCycleLengths.V2K14FixedAffine
public import DistinctCycleLengths.V2K14FixedSpheres
public import DistinctCycleLengths.V2K14FixedSimplices
public import DistinctCycleLengths.V2K14FixedProducts
public import DistinctCycleLengths.V2K14FixedPrescribed
public import DistinctCycleLengths.V2K14FixedTilt

/-! All 969 actual fixed-layer joint laws and their aggregate objective.
The capacity condition is a further statement about this family's cycle measure. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset MetricFamily V2K14.Prescribed
noncomputable section

abbrev FixedIndex := Fin affineRows.length ⊕ Fin sphereRows.length ⊕ Fin simplexRows.length ⊕
  Fin productRows.length ⊕ Unit ⊕ Unit ⊕ Unit

def fixedFamily : MetricFamily FixedIndex :=
  merge (family affineRows) (merge (sphereFamily sphereRows) (merge (simplexFamily simplexRows)
    (merge (productFamily productRows) (merge (one k33.graph k33.law)
      (merge (one tetra.graph tetra.law) (one tiltedRow.base.graph tiltedRow.law))))))

theorem fixed_count : Fintype.card FixedIndex = 969 := by
  simp only [FixedIndex,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,sphere_count,
    simplex_count,product_count,affineCount]

theorem fixed_admissible : fixedFamily.Admissible := by
  apply merge_admissible _ _ affine_admissible
  apply merge_admissible _ _ sphere_admissible
  apply merge_admissible _ _ simplex_admissible
  apply merge_admissible _ _ product_admissible
  apply merge_admissible
  · intro _
    have h := V2K14.Prescribed.admissible k33 k33_valid
    exact ⟨h.1,k33_connected,h.2⟩
  apply merge_admissible
  · intro _
    have h := V2K14.Prescribed.admissible tetra tetra_valid
    exact ⟨h.1,tetra_connected,h.2⟩
  · intro _
    have h := tiltedRow.admissible tilted_valid
    exact ⟨h.1,tiltedRow.base.connected,h.2⟩

theorem fixed_profit : 2*fixedFamily.integratedRank - fixedFamily.integratedCost =
    (40649654916534944740664800577901549537392983300554977019/
      1600000000000000000000000000000000000000000000000000000000 : ℝ) := by
  simp only [fixedFamily,merge_gain,one_gain,affine_profit,sphere_profit,simplex_profit,product_profit]
  have hk := k33_gain
  have ht := tetra_gain
  have hb := tilted_gain
  change _ + (_ + (_ + (_ + ((2*4*k33.law.real Set.univ - _) +
    ((2*3*tetra.law.real Set.univ - _) + (2*11*tiltedRow.law.real Set.univ - _)))))) = _
  rw [hk,ht,hb]
  norm_num

end
end DistinctCycleLengths.V2K14Fixed
