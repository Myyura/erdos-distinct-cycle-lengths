module
public import DistinctCycleLengths.OpeningDetachedState
public import DistinctCycleLengths.OpeningClassify
public import DistinctCycleLengths.OpeningWholeBlock

/-! Recursion from leaves to the root on an actual network. The common
subtree budget is independent of the choice of the opening threshold. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.NetworkRecursion
open RigidApex NetworkBudget NetworkRoster
open scoped Classical

theorem all_node_openings : NodeOpenings := by
  refine ⟨2,by norm_num,?_⟩
  intro N
  let R := (network_realization N).some
  refine ⟨R,fun U _ => ?_⟩
  have glue : LayoutGlue R.diagram U := fun _ Z L nl per balance states =>
    ⟨Detached.state Z L states nl per balance⟩
  let s := (classify_states R.diagram U glue R.tree.root).some
  exact ⟨s.rootOutput R⟩

theorem all_graph_openings (counts : DeletionInputs) : GraphOpenings :=
  graph_openings_of_networks counts (network_openings_of_nodes counts all_node_openings)

theorem structure_of_rigid_counts (counts : DeletionInputs) : Exhaustion.Structure46 :=
  structure_of_graph_openings (all_graph_openings counts)

end DistinctCycleLengths.Structure.NetworkRecursion
