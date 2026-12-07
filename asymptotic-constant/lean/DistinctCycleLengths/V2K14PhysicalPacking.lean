module
public import DistinctCycleLengths.V2K14FixedFamily
public import DistinctCycleLengths.V2K14MovingPacking

/-! The 4,119 source graph laws in the lower certificate. Their joint
metrics are admissible and give the indicated exact profit before completion. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open MetricFamily V2K14Fixed
noncomputable section

abbrev PhysicalIndex := FixedIndex ⊕ (Fin V2K14Moving.rows.length ⊕ Fin Tetra.rows.length)
def physical : MetricFamily PhysicalIndex := fixedFamily.join V2K14Moving.packing

theorem physical_count : Fintype.card PhysicalIndex = 4119 := by
  simp only [PhysicalIndex,Fintype.card_sum,Fintype.card_fin,V2K14Moving.count]
  decide +kernel

theorem physical_admissible : physical.Admissible :=
  merge_admissible _ _ fixed_admissible V2K14Moving.packing_admissible

theorem physical_cycle_measure :
    physical.cycleMeasure = fixedFamily.cycleMeasure + V2K14Moving.packing.cycleMeasure :=
  (join_budgets ..).2.2

theorem physical_profit : 2*physical.integratedRank - physical.integratedCost =
    (40649654916534944740664800577901549537392983300554977019 /
      1600000000000000000000000000000000000000000000000000000000 : ℝ) +
    2*(18554719768644190562849/25000000000000000000000) -
      696890264495936827456615988513/640000000000000000000000000000 := by
  rw [physical,merge_gain,fixed_profit,
    V2K14Moving.packing_rank,V2K14Moving.packing_cost]
  ring

end
end DistinctCycleLengths.V2K14
