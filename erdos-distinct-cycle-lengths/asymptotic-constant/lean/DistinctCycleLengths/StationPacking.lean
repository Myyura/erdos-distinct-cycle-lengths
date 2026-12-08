module
public import DistinctCycleLengths.StationAllRows
public import DistinctCycleLengths.StationSmallRows
public import DistinctCycleLengths.StationLargePieces
public import DistinctCycleLengths.ExhaustionTheorems

/-! Lemma 4.9 and its application to the exhaustion theorem. The actual
families and thresholds come from the station packet decomposition. -/
@[expose] public section
namespace DistinctCycleLengths
open Exhaustion Mesh.Cutoff Filter Asymptotics

theorem Stations.finite_packet_split : Stations.FinitePacketSplit :=
  Stations.finite_split_of_rows (fun _ _ _ => Stations.large_packet_pieces) Stations.small_row_split

theorem stations_packing_of_balanced {C : ℝ} (cn : 0≤C) (cuts : WholeBalancedCuts C) : Packets49 :=
  Stations.packets_of_finite_split cn cuts Stations.finite_packet_split

theorem theorem_1_2_of_rigid_and_structure (h : RigidApex.DeletionInputs) (structureLemma : Structure46) :
    Paper.prescribedOrderRate :=
  theorem_1_2_of_station_inputs h structureLemma (stations_packing_of_balanced (by norm_num) (Structure.balanced_block_cut h))

theorem corollary_6_2_of_rigid_and_structure (h : RigidApex.DeletionInputs) (structureLemma : Structure46) :
    minimumError =o[atTop] (fun r : ℕ => (r:ℝ)^2/Paper.logScale r) :=
  minimum_rate_of_prescribed_order (theorem_1_2_of_rigid_and_structure h structureLemma)

theorem main_theorems_of_rigid_and_structure (h : RigidApex.DeletionInputs) (structureLemma : Structure46) :
    Paper.limitFormula ∧ Paper.prescribedOrderRate ∧ Paper.effectiveApproximation ∧ Paper.numericalBounds :=
  ⟨theorem_1_1,theorem_1_2_of_rigid_and_structure h structureLemma,theorem_1_3_of_rigid_inputs h,theorem_1_4⟩

end DistinctCycleLengths
