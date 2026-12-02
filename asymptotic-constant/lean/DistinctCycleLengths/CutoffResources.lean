module

public import DistinctCycleLengths.CutoffBlocks
public import DistinctCycleLengths.MetricSpanningTrees

/-! Resource bounds for any edge-disjoint pieces of a connected source.
A fixed spanning tree charges every unit of piece rank to a different
original non-tree edge. Surviving cycles retain their original edge sets. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision BlockSplit EarCount MetricTrees
open scoped Classical BigOperators
noncomputable section
variable {m n : ℕ} (G : Edges m n)

theorem cycle_resources {P : Finset (Piece G)} (sep : Separate G P) {S : Finset (Fin m)}
    (inc : ∀ p ∈ P, edges G p ⊆ S) :
    ∑ p ∈ P, (pieceCycles G p).card ≤ ((cycles G).filter (· ⊆ S)).card := by
  have ds {p q} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) : Disjoint (pieceCycles G p) (pieceCycles G q) := by
    apply disjoint_left.mpr
    intro C hc hd
    obtain ⟨hC,hp'⟩ := mem_filter.mp hc
    obtain ⟨e,he⟩ := ((mem_cycles_iff G C).mp hC).1.1
    exact disjoint_left.mp (sep p hp q hq ne) (hp' he) ((mem_filter.mp hd).2 he)
  rw [← card_biUnion (fun p hp q hq ne => ds hp hq ne)]
  apply card_le_card
  intro C hc
  obtain ⟨p,hp,hC⟩ := mem_biUnion.mp hc
  obtain ⟨h,h'⟩ := mem_filter.mp hC
  exact mem_filter.mpr ⟨h,h'.trans (inc p hp)⟩

theorem rank_outside_forest {T : Finset (Fin m)} (ht : Independent G T) (p : Piece G) :
    pieceRank G p ≤ (edges G p \ T).card := by
  let A := edges G p
  let U := verts G p
  have sub : support G (A ∩ T) ⊆ U := by
    intro v hv
    rcases mem_union.mp hv with h|h <;> obtain ⟨e,he,rfl⟩ := mem_image.mp h
    · exact (p.property.2.1 e (mem_inter.mp he).1).1
    · exact (p.property.2.1 e (mem_inter.mp he).1).2
  obtain ⟨e,he⟩ := p.property.1
  have v : (G e).1 ∈ U := (p.property.2.1 e he).1
  have iv := independent_card sub v (fun s hs => ht s (hs.trans inter_subset_right))
  have sz := card_sdiff_add_card_inter A T
  have pos := card_pos.mpr (show U.Nonempty from ⟨_,v⟩)
  change A.card + 1 - U.card ≤ (A \ T).card
  omega

theorem rank_resources (conn : connectedOn G univ univ = true) {P : Finset (Piece G)}
    (sep : Separate G P) : ∑ p ∈ P, pieceRank G p ≤ m+1-n := by
  have conn' : spans G univ := by
    have hc := (cut_iff_vertex G univ).mp conn
    simpa [spans] using hc
  obtain ⟨T,hT,_⟩ := exists_tree_subset G conn'
  have ht := tree_independent G hT
  apply (sum_le_sum (fun p _ => rank_outside_forest G ht p)).trans
  rw [← card_biUnion (fun p hp q hq ne => (sep p hp q hq ne).mono sdiff_subset sdiff_subset)]
  have inc : P.biUnion (fun p => edges G p \ T) ⊆ univ \ T := by
    intro e he
    obtain ⟨p,_,h⟩ := mem_biUnion.mp he
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
  have sz := ((mem_trees G).mp hT).2
  exact (card_le_card inc).trans_eq (by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega)

end
end DistinctCycleLengths.Mesh.Cutoff
