module
public import DistinctCycleLengths.ExhaustionMeshes
public import DistinctCycleLengths.RigidConsequences
public import DistinctCycleLengths.MinimumRate
public import DistinctCycleLengths.NumericalTheorem

/-! Main paper statements obtained from the two rigid-graph inputs and
the structural decomposition and packing of station families. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter Asymptotics Exhaustion

theorem theorem_1_2_of_station_inputs (h : RigidApex.DeletionInputs)
    (structureLemma : Structure46) (packets : Packets49) : Paper.prescribedOrderRate :=
  prescribed_rate_of_meshes (matching_of_rigid_inputs h)
    (uniform_meshes_of_balanced_structure_packets (by norm_num) (Structure.balanced_block_cut h) structureLemma packets)

theorem corollary_6_2_of_station_inputs (h : RigidApex.DeletionInputs)
    (structureLemma : Structure46) (packets : Packets49) :
    minimumError =o[atTop] (fun r : ℕ => (r:ℝ)^2/Paper.logScale r) :=
  minimum_rate_of_prescribed_order (theorem_1_2_of_station_inputs h structureLemma packets)

theorem main_theorems_of_station_inputs (h : RigidApex.DeletionInputs)
    (structureLemma : Structure46) (packets : Packets49) :
    Paper.limitFormula ∧ Paper.prescribedOrderRate ∧ Paper.effectiveApproximation ∧ Paper.numericalBounds :=
  ⟨theorem_1_1,theorem_1_2_of_station_inputs h structureLemma packets,theorem_1_3_of_rigid_inputs h,theorem_1_4⟩

end DistinctCycleLengths
