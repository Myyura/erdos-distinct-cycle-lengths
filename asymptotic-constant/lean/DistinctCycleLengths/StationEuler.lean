module
public import DistinctCycleLengths.StationFamilies
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Euler rank and the underlying tree of a station component. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount MetricTrees TwoTrees SimpleGraph
open scoped Classical
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

theorem TreeRow.station_size (i : Fin r.stationCount) :
    r.privateVertices i + 2 ≤ r.privateEdges i + 1 := by
  let j := Fintype.equivFin (External (Fin (r.privateVertices i)))
  let H := labelled (Equiv.refl _) j (r.station i)
  have conn : spans H univ := by
    refine ⟨⟨j (.inl false),trivial⟩,?_⟩
    intro c agree x _ y _
    obtain ⟨a,rfl⟩ := j.surjective x
    obtain ⟨b,rfl⟩ := j.surjective y
    apply (r.networkConnected i).2 (c ∘ j) _ a trivial b trivial
    intro e _ _ _
    exact agree e (mem_univ _) trivial trivial
  have size := spans_size H conn
  simpa [External,add_comm] using size

theorem TreeRow.rank_eq (count : 1≤r.stationCount) :
    m+1-n = (∑ i,r.stationRank i) + (r.stationCount-1) := by
  have em := Fintype.card_congr r.edge
  have vn := Fintype.card_congr r.vertex
  simp only [OutE,OutV,Private,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Fintype.card_option] at em vn
  have per (i : Fin r.stationCount) : r.stationRank i+(r.privateVertices i+1)=r.privateEdges i := by
    have := r.station_size i
    dsimp [TreeRow.stationRank]; omega
  simp_rw [← per] at em
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at em
  rw [← r.treeSize] at vn
  omega

noncomputable def TreeRow.simpleTree := skeleton r.tree univ

theorem TreeRow.isTree : r.simpleTree.IsTree := by
  classical
  have sp : spans r.tree univ := by simpa [spans] using r.connected
  have conn := (spans_iff r.tree univ).mp sp
  let T := r.simpleTree
  have upper := (card_le_card (skeleton_edges_subset r.tree univ)).trans card_image_le
  change T.edgeFinset.card ≤ (univ : Finset (Fin r.treeEdges)).card at upper
  simp only [card_univ,Fintype.card_fin] at upper
  have lo := conn.card_vert_le_card_edgeSet_add_one
  change Nat.card (Fin r.treeVertices) ≤ Nat.card T.edgeSet+1 at lo
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  simp only [Nat.card_eq_fintype_card,Fintype.card_fin,← edgeFinset_card] at lo ⊢
  have := r.treeSize
  change T.edgeFinset.card+1=r.treeVertices
  omega

end DistinctCycleLengths.Stations
