module
public import DistinctCycleLengths.StationPrivateForest
public import DistinctCycleLengths.StationPacketPieces

/-! Edge-disjoint blocks contained in designated stations are collectively
charged to each station's cycle rank once. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount Mesh.Cutoff TwoTrees MetricTrees
open scoped Classical
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

theorem TreeRow.private_rank_sum {P : Finset (Mesh.Cutoff.Piece G)} (sep : Separate G P) {i : Fin r.stationCount}
    (inside : ∀ p∈P,edges G p ⊆ r.stationEdges i) :
    (∑ p∈P,pieceRank G p) ≤ r.stationRank i := by
  obtain ⟨T,_,ht,ct⟩ := r.private_forest i
  apply (sum_le_sum (s:=P) (fun p _ => rank_outside_forest G ht p)).trans
  rw [←card_biUnion (fun p hp q hq ne => (sep p hp q hq ne).mono sdiff_subset sdiff_subset)]
  rw [←ct]
  exact card_le_card (biUnion_subset.mpr fun p hp => fun e he => mem_sdiff.mpr ⟨inside p hp (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)

theorem TreeRow.station_charge {P : Finset (Mesh.Cutoff.Piece G)} (sep : Separate G P) (S : Finset (Fin r.stationCount))
    (inside : ∀ p∈P,∃ i∈S,edges G p ⊆ r.stationEdges i) :
    (∑ p∈P,pieceRank G p) ≤ ∑ i∈S,r.stationRank i := by
  classical
  let rows (i) := P.filter (fun p => edges G p ⊆ r.stationEdges i)
  have bound (i) : (∑ p∈rows i,pieceRank G p) ≤ r.stationRank i :=
    r.private_rank_sum (fun p hp q hq diff => sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 diff)
      (fun _ hp => (mem_filter.mp hp).2)
  apply le_trans _ (sum_le_sum (s:=S) (fun i _ => bound i))
  simp only [rows,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  obtain ⟨i,hi,inc⟩ := inside p hp
  exact (show pieceRank G p = (if edges G p ⊆ r.stationEdges i then pieceRank G p else 0) by simp [inc]).le.trans
    (single_le_sum (fun a _ => Nat.zero_le (if edges G p ⊆ r.stationEdges a then pieceRank G p else 0)) hi)

theorem TreeRow.private_rank {p : Mesh.Cutoff.Piece G} {i : Fin r.stationCount} (inc : edges G p ⊆ r.stationEdges i) :
    pieceRank G p ≤ r.stationRank i := by
  have h := r.private_rank_sum (P:={p}) (i:=i) (by simp [Separate]) (fun z hz => (mem_singleton.mp hz).symm ▸ inc)
  simpa using h

theorem TreeRow.large_private {p : Mesh.Cutoff.Piece G} {i : Fin r.stationCount} {H : ℕ}
    (inc : edges G p ⊆ r.stationEdges i) (many : 2^H < (pieceCycles G p).card) : H < r.stationRank i := by
  let K := Mesh.BlockSplit.encoded G p.property.2.1
  have block := Mesh.BlockSplit.encoded_block G p.property.2.1 p.property.2.2
  have conn : spans K univ := by simpa [K,spans] using block_connected block
  have bound : (cycles K).card ≤ 2^(pieceRank G p) := cycle_upper K conn
  rw [piece_cycle_count] at many
  by_contra! low
  have max := Nat.pow_le_pow_right (n:=2) (by decide) ((r.private_rank inc).trans low)
  exact many.not_ge (bound.trans max)

end DistinctCycleLengths.Stations
end
