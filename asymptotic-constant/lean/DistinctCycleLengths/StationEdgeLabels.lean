module
public import DistinctCycleLengths.StationHullVertices

/-! The original edge labels of the tree correspond bijectively to
its simple graph edges. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset SimpleGraph Mesh Mesh.Subdivision MetricTrees
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

theorem has_label (e : r.simpleTree.edgeSet) : ∃ i,edgeLabel r.tree i=e.val := by
  have orig := skeleton_edges_subset r.tree univ (mem_edgeFinset.mpr e.property)
  obtain ⟨i,_,eq⟩ := mem_image.mp orig
  exact ⟨i,eq⟩

def TreeRow.treeLabel : r.simpleTree.edgeSet ≃ Fin r.treeEdges :=
  let f (e : r.simpleTree.edgeSet) := (has_label r e).choose
  let inject : Function.Injective f := fun a b eq => Subtype.ext
    ((has_label r a).choose_spec.symm.trans ((congrArg (edgeLabel r.tree) eq).trans (has_label r b).choose_spec))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inject,by
    have size := (isTree_iff_connected_and_card.mp r.isTree).2
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin] at size
    rw [Fintype.card_fin]; have := r.treeSize; omega⟩)

theorem TreeRow.treeLabel_spec (e : r.simpleTree.edgeSet) :
    edgeLabel r.tree (r.treeLabel e)=e.val := (has_label r e).choose_spec

theorem TreeRow.treeLabel_inverse (e : Fin r.treeEdges) :
    (r.treeLabel.symm e).val=edgeLabel r.tree e := by
  simpa using (r.treeLabel_spec (r.treeLabel.symm e)).symm

end
end DistinctCycleLengths.Stations
