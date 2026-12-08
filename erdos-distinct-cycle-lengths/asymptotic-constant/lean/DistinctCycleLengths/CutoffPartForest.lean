module

public import DistinctCycleLengths.CutoffSmallRank

/-! A spanning forest restricted to a connected labelled subgraph pays
for the total rank of any edge-disjoint list of blocks inside that subgraph. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset EarCount MetricTrees Subdivision BlockSplit
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n) {A : Finset (Fin m)} {U : Finset (Fin n)} (ins : Inside G A U)

theorem tree_image_independent {T : Finset (Fin A.card)} (tree : T ∈ trees (encoded G ins)) :
    Independent G (T.map (edgeEmbedding A)) := by
  let H := encoded G ins
  let e := edgeEmbedding A
  let v := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have ends (i) : G (e i) = (v (H i).1,v (H i).2) := by simp [H,encoded,labelled,e,v,edgeEmbedding,restricted]
  intro B sub even
  by_contra! ne
  obtain ⟨C,hC,cb⟩ := even_contains_cycle G even ne
  have incl : C ⊆ T.image e := by rw [← map_eq_image]; exact cb.trans sub
  obtain ⟨s,st,eq⟩ := subset_image_iff.mp incl
  rw [← map_eq_image] at eq
  have cyc := (mem_cycles_iff H s).mpr (reflect_cycle H G e v ends (eq ▸ (mem_cycles_iff G C).mp hC))
  exact no_tree_cycle H tree cyc st

theorem subgraph_rank_resources (conn : spans (encoded G ins) univ) (P : Finset (Piece G))
    (sep : Separate G P) (inc : ∀ p ∈ P, edges G p ⊆ A) :
    ∑ p ∈ P, pieceRank G p ≤ A.card+1-U.card := by
  obtain ⟨t,ht,_⟩ := exists_tree_subset (encoded G ins) conn
  let T := t.map (edgeEmbedding A)
  have tr : Independent G T := tree_image_independent G ins ht
  have tc : T.card+1=U.card := by simpa [T] using ((mem_trees _).mp ht).2
  have ta : T ⊆ A := by
    intro e he; obtain ⟨j,_,rfl⟩ := mem_map.mp he; exact (A.equivFin.symm j).property
  have budget (p : Piece G) : pieceRank G p ≤ (edges G p \ T).card := by
    let E := edges G p
    let V := verts G p
    have sub : support G (E ∩ T) ⊆ V := by
      intro x hx
      rcases mem_union.mp hx with h|h <;> obtain ⟨e,he,rfl⟩ := mem_image.mp h
      · exact (p.property.2.1 e (mem_inter.mp he).1).1
      · exact (p.property.2.1 e (mem_inter.mp he).1).2
    obtain ⟨e,he⟩ := p.property.1
    have v : (G e).1 ∈ V := (p.property.2.1 e he).1
    have iv := independent_card sub v (fun s hs => tr s (hs.trans inter_subset_right))
    have sz := card_sdiff_add_card_inter E T
    have pos := card_pos.mpr (show V.Nonempty from ⟨_,v⟩)
    change E.card+1-V.card ≤ (E \ T).card
    omega
  apply (sum_le_sum (fun p _ => budget p)).trans
  rw [← card_biUnion (fun p hp q hq ne => (sep p hp q hq ne).mono sdiff_subset sdiff_subset)]
  have bound : P.biUnion (fun p => edges G p \ T) ⊆ A \ T := by
    intro e he; obtain ⟨p,hp,h⟩ := mem_biUnion.mp he
    exact mem_sdiff.mpr ⟨inc p hp (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  exact (card_le_card bound).trans_eq (by rw [card_sdiff_of_subset ta]; omega)

end
end DistinctCycleLengths.Mesh.Cutoff
