module
public import DistinctCycleLengths.StructureStationDetach

/-! Retain the light stations on their original tree and detach the other
two-terminal networks. This costs at most one Euler rank per detached station. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees Mesh Mesh.Subdivision RigidApex Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {m n : ℕ} {G : Edges m n} (t : EmbeddedTree G)

structure Retained (L : Finset (Fin t.row.stationCount)) where
  tree : EmbeddedTree G
  index : Fin tree.row.stationCount ≃ ↥L
  sameRank : ∀ j,tree.row.stationRank j=t.row.stationRank (index j).val
  noDetached : ∀ e (i : Fin t.row.stationCount),i∉L → ∀ b,tree.edge e ≠ (t.netEmbedding i).edge b

theorem EmbeddedTree.retain (L : Finset (Fin t.row.stationCount)) (ne : L.Nonempty) : Nonempty (Retained t L) := by
  have : Nonempty ↥L := ne.to_subtype
  let s (j : ↥L) := t.row.site j.val
  let N (j : ↥L) := t.row.station j.val
  let l := labelled_tree_row t.row.tree s N t.row.connected (by simpa using t.row.treeSize)
    (fun j => t.row.networkConnected j.val)
  let em := (restrictStations t.row.tree t.row.site t.row.station L).trans t.modelEmbedding
  let out := l.embed (whole_collapsed t.row.tree s N t.row.connected (fun j => t.row.networkConnected j.val))
    em.edge em.vertex em.incidence (fun j => t.loopless j.val) (fun j => t.marked j.val)
  refine ⟨⟨out,l.index,?_,?_⟩⟩
  · intro j
    change l.row.stationRank j=_
    rw [l.station_rank]
    simp [TreeRow.stationRank,External,add_comm]
    rfl
  · intro e i hi b eq
    obtain ⟨a,rfl⟩ := l.iso.edge.surjective e
    change t.modelEmbedding.edge ((restrictStations t.row.tree t.row.site t.row.station L).edge
        (l.iso.edge.symm (l.iso.edge a))) = t.modelEmbedding.edge (.inr ⟨i,b⟩) at eq
    rw [Equiv.symm_apply_apply] at eq
    have hit := t.modelEmbedding.edge.injective eq
    rcases a with a|⟨j,c⟩
    · contradiction
    · have ij : j.val=i := congrArg Sigma.fst (Sum.inr.inj hit)
      exact hi (ij ▸ j.property)

theorem EmbeddedTree.networks_separate (i j : Fin t.row.stationCount) (ne : i≠j) (b c) :
    (t.netEmbedding i).edge b ≠ (t.netEmbedding j).edge c := by
  intro eq
  change t.modelEmbedding.edge (.inr ⟨i,b⟩)=t.modelEmbedding.edge (.inr ⟨j,c⟩) at eq
  exact ne (congrArg Sigma.fst (Sum.inr.inj (t.modelEmbedding.edge.injective eq)))

theorem Retained.charge {L : Finset (Fin t.row.stationCount)} (h : Retained t L) (ne : L.Nonempty) :
    (t.m+1-t.n) = (h.tree.m+1-h.tree.n) + (∑ i∈univ\L,(t.net i).rank) + (univ\L).card := by
  have old := t.row.rank_eq (by obtain ⟨i,_⟩:=ne; have:=i.isLt; omega)
  have ct : h.tree.row.stationCount=L.card := by simpa using Fintype.card_congr h.index
  have lt := h.tree.row.rank_eq (by have := ne.card_pos; omega)
  have localSum : (∑ j,h.tree.row.stationRank j) = ∑ i∈L,t.row.stationRank i := by
    simp_rw [h.sameRank]
    exact (h.index.sum_comp (fun j => t.row.stationRank j.val)).trans (sum_coe_sort ..)
  have whole := sum_sdiff (f:=t.row.stationRank) (subset_univ L)
  have size := card_sdiff_add_card_eq_card (subset_univ L)
  simp only [card_univ,Fintype.card_fin] at size
  change t.m+1-t.n=(h.tree.m+1-h.tree.n)+(∑ i∈univ\L,t.row.stationRank i)+(univ\L).card
  have := ne.card_pos
  omega

theorem EmbeddedTree.charge_detach_all : (t.m+1-t.n) ≤ (∑ i,(t.net i).rank)+t.row.stationCount := by
  by_cases h : 1≤t.row.stationCount
  · have z := t.row.rank_eq h
    change _ ≤ (∑ i,t.row.stationRank i)+_
    omega
  · have zero : t.row.stationCount=0 := by omega
    have no (i : Fin t.row.stationCount) : False := by have := i.isLt; omega
    have em := Fintype.card_congr t.row.edge
    have vn := Fintype.card_congr t.row.vertex
    have pe : (∑ i,t.row.privateEdges i)=0 := sum_eq_zero (fun i _ => (no i).elim)
    have pv : (∑ i,t.row.privateVertices i)=0 := sum_eq_zero (fun i _ => (no i).elim)
    simp [OutE,OutV,Private,Fintype.card_sigma,pe,pv] at em vn
    have := t.row.treeSize
    omega

end DistinctCycleLengths.Structure
