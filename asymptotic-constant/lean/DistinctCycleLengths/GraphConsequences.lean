module
public import DistinctCycleLengths.RootedExistence
public import DistinctCycleLengths.RigidRemovable
public import DistinctCycleLengths.PaperReductions
public import DistinctCycleLengths.StructureOpeningGraph

/-! After proving marked removable edges and rooted decomposition, only
the disjoint-pair cycle count is needed for the sharp inverse mesh error.
The prescribed-order theorem also uses the finite pruning construction. -/
@[expose] public section
namespace DistinctCycleLengths
open Mesh Mesh.Cutoff RigidApex
theorem theorem_1_3_of_pair_count (pairs : IndependentPairBound) : Paper.effectiveApproximation :=
  theorem_1_3_of_rigid_inputs (deletionInputs_of_pair_bound pairs)

theorem lemma_4_3_of_pair_count (pairs : IndependentPairBound) : WholeBalancedCuts 256000 :=
  Structure.balanced_block_cut (deletionInputs_of_pair_bound pairs)

theorem main_theorems_of_pair_count_and_graph_openings (pairs : IndependentPairBound)
    (graph : Structure.GraphOpenings) :
    Paper.limitFormula ∧ Paper.prescribedOrderRate ∧ Paper.effectiveApproximation ∧ Paper.numericalBounds :=
  main_theorems_of_rigid_and_structure (deletionInputs_of_pair_bound pairs) (Structure.structure_of_graph_openings graph)

end DistinctCycleLengths
