module
public import DistinctCycleLengths.StructureNetworkWeight
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Removing edges from a spanning tree creates at most one new
component per removed edge. Components will be the retained station trees. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset SimpleGraph RigidApex TwoTrees Mesh.Subdivision
open scoped Classical
variable {V : Type*} [Fintype V] (T H : SimpleGraph V) [DecidableRel T.Adj] [DecidableRel H.Adj]

def removedLabels := (univ : Finset T.edgeSet).filter (fun e => e.val∉H.edgeSet)

theorem components_of_removal (ht : T.Connected) [Fintype H.ConnectedComponent] :
    Fintype.card H.ConnectedComponent ≤ (removedLabels T H).card+1 := by
  let f (e : ↥(removedLabels T H)) :=
    onEnds H.connectedComponentMk (ends T e.val)
  have joined : Whole f := by
    refine ⟨⟨H.connectedComponentMk ht.nonempty.some,trivial⟩,?_⟩
    intro c agree a _ b _
    obtain ⟨v,rfl⟩ := a.exists_rep
    obtain ⟨w,rfl⟩ := b.exists_rep
    apply (whole_ends T ht).2 (c ∘ H.connectedComponentMk) _ v trivial w trivial
    intro e _ _ _
    by_cases inc : e.val∈H.edgeSet
    · have adj : H.Adj (ends T e).1 (ends T e).2 := H.mem_edgeSet.mp (by rw [show s((ends T e).1,(ends T e).2)=e.val from e.val.out_eq]; exact inc)
      exact congrArg c (ConnectedComponent.connectedComponentMk_eq_of_adj adj)
    · exact agree ⟨e,mem_filter.mpr ⟨mem_univ _,inc⟩⟩ trivial trivial trivial
  simpa using whole_edge_budget f joined

variable (sub : H ≤ T)
include sub in
omit [Fintype V] [DecidableRel T.Adj] [DecidableRel H.Adj] in
theorem forestComponent_tree (ht : T.IsTree) (c : H.ConnectedComponent) : c.toSimpleGraph.IsTree :=
  (ht.isAcyclic.anti sub).isTree_connectedComponent c

end DistinctCycleLengths.Structure
