module

public import DistinctCycleLengths.MeshBoundedBlocks

/-! A finite decomposition of any surviving edge set into disjoint
labelled cyclic blocks. The same finite space of labels serves every
state of the edge-failure process. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset Subdivision BlockSplit EarCount
open scoped BigOperators Classical
noncomputable section

variable {m n : ℕ} (G : Edges m n)
abbrev Piece := {p : Finset (Fin m) × Finset (Fin n) //
  p.1.Nonempty ∧ Inside G p.1 p.2 ∧ RawBlock G p.1 p.2}

def edges (p : Piece G) := p.val.1
def verts (p : Piece G) := p.val.2
def pieceRank (p : Piece G) := (edges G p).card+1-(verts G p).card
def pieceCycles (p : Piece G) := (cycles G).filter (· ⊆ edges G p)
def pieceCost (w : Fin m → ℝ) (p : Piece G) := ∑ e ∈ edges G p, w e

def Separate (P : Finset (Piece G)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (edges G p) (edges G q)

private theorem vertex_nonempty {A : Finset (Fin m)} {U : Finset (Fin n)} (h : RawBlock G A U) : U.Nonempty := by
  apply card_pos.mp
  rcases h with ⟨-,h⟩|⟨-,⟨h,-⟩|⟨h,-⟩⟩ <;> omega

theorem extract_pieces {A : Finset (Fin m)} {U : Finset (Fin n)} (dec : Decomposition G A U) :
    ∃ P : Finset (Piece G), Separate G P ∧ (∀ p ∈ P, edges G p ⊆ A) ∧
      A.card+1-U.card ≤ ∑ p ∈ P, pieceRank G p := by
  induction dec with
  | trivial zero => exact ⟨∅,by simp [Separate],by simp,by simp [zero]⟩
  | @block A U inside raw =>
    by_cases ne : A.Nonempty
    · let p : Piece G := ⟨(A,U),ne,inside,raw⟩
      refine ⟨{p},by simp [Separate],?_,?_⟩
      · intro q hq; rw [mem_singleton.mp hq]; exact Subset.rfl
      · simp [p,pieceRank,edges,verts]
    · have := (vertex_nonempty G raw).card_pos
      have empty := not_nonempty_iff_eq_empty.mp ne
      refine ⟨∅,by simp [Separate],by simp,?_⟩
      simp [empty]; omega
  | @split A U L R V W eq dis rank _ _ left right =>
    obtain ⟨P,sepP,incP,rP⟩ := left
    obtain ⟨Q,sepQ,incQ,rQ⟩ := right
    have cross {p q} (hp : p ∈ P) (hq : q ∈ Q) : Disjoint (edges G p) (edges G q) :=
      dis.mono (incP p hp) (incQ q hq)
    have pq : Disjoint P Q := disjoint_left.mpr fun p hp hq =>
      p.property.1.ne_empty (disjoint_self.mp (cross hp hq))
    refine ⟨P ∪ Q,?_,?_,?_⟩
    · intro p hp q hq hn
      rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
      · exact sepP p hp q hq hn
      · exact cross hp hq
      · exact (cross hq hp).symm
      · exact sepQ p hp q hq hn
    · intro p hp
      rw [← eq]
      rcases mem_union.mp hp with h|h
      · exact (incP p h).trans subset_union_left
      · exact (incQ p h).trans subset_union_right
    · rw [sum_union pq]
      omega

/-- Canonical choices depend only on edge and vertex labels, never on
the metric parameters. -/
def decomposeSet (A : Finset (Fin m)) (U : Finset (Fin n)) (inside : Inside G A U) (ne : U.Nonempty) :=
  (extract_pieces G (decompose G A U inside ne)).choose

theorem decomposition_bounds (A : Finset (Fin m)) (U : Finset (Fin n)) (inside : Inside G A U) (ne : U.Nonempty) :
    Separate G (decomposeSet G A U inside ne) ∧
    (∀ p ∈ decomposeSet G A U inside ne, edges G p ⊆ A) ∧
    A.card+1-U.card ≤ ∑ p ∈ decomposeSet G A U inside ne, pieceRank G p :=
  (extract_pieces G (decompose G A U inside ne)).choose_spec

theorem cost_bound (P : Finset (Piece G)) (sep : Separate G P) (A : Finset (Fin m))
    (inside : ∀ p ∈ P, edges G p ⊆ A) (w : Fin m → ℝ) (pos : ∀ e, 0 ≤ w e) :
    (∑ p ∈ P, pieceCost G w p) ≤ ∑ e ∈ A, w e := by
  unfold pieceCost
  rw [← sum_biUnion (fun p hp q hq ne => sep p hp q hq ne)]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr inside) (fun e _ _ => pos e)

theorem active_rank_bound (p : Piece G) {k : ℕ} (active : k^2 < (pieceCycles G p).card) :
    2*k*pieceRank G p ≤ 3*(pieceCycles G p).card := by
  let H := encoded G p.property.2.1
  have bound := cyclic_block_cycle_count H (encoded_block G p.property.2.1 p.property.2.2)
  have inc := (leaf_estimates G (fun _ => 0) p.property.2.1).1
  change pieceRank G p * (pieceRank G p+1) / 2 ≤ (cycles H).card at bound
  change (cycles H).card ≤ (pieceCycles G p).card at inc
  let q := (pieceCycles G p).card
  let b := pieceRank G p
  change 2*k*b ≤ 3*q
  change b*(b+1)/2 ≤ _ at bound
  change (cycles H).card ≤ q at inc
  have hh : b*(b+1) ≤ 2*q+1 := by omega
  change k^2 < q at active
  by_cases hb : b=0
  · simp [hb]
  zify at hh active ⊢
  nlinarith [sq_nonneg ((k:ℤ) - b)]

end
end DistinctCycleLengths.Mesh.Cutoff
