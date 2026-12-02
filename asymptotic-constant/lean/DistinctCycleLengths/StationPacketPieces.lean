module
public import DistinctCycleLengths.StationHullVertices
public import DistinctCycleLengths.CutoffBlocks

/-! Each station packet is cut out of its original labelled component.
Its retained tree and station labels give an Euler-rank lower bound on
the cyclic blocks into which it decomposes. -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.BlockSplit Mesh.Cutoff TwoTrees
open scoped Classical
noncomputable section
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.packetEdges (s : Finset (Fin r.stationCount)) : Finset (Fin m) :=
  ((r.keptTree s).disjSum (s.sigma (fun _ => univ))).map r.edge.toEmbedding
def TreeRow.packetVertices (s : Finset (Fin r.stationCount)) : Finset (Fin n) :=
  ((insertNone (r.keptVertices s)).disjSum (s.sigma (fun _ => univ))).map r.vertex.toEmbedding

theorem TreeRow.packet_inside (s : Finset (Fin r.stationCount)) : Inside G (r.packetEdges s) (r.packetVertices s) := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_map.mp he
  simp only [Equiv.toEmbedding_apply,r.incidence]
  have port_mem {i : Fin r.stationCount} (hi : i∈s) (y : External (Fin (r.privateVertices i))) :
      r.vertex (outPort r.site i y) ∈ r.packetVertices s := by
    apply mem_map_of_mem
    rcases y with b|w
    · cases b
      · exact mem_disjSum.mpr (.inl ⟨_,by simpa [TreeRow.keptVertices] using site_mem_hull r.simpleTree r.isTree r.site hi,rfl⟩)
      · simp [outPort]
    · simp [outPort,hi]
  cases z with
  | inl e =>
    have keep : e ∈ r.keptTree s := by simpa using hz
    obtain ⟨h₁,h₂⟩ := r.hull_inside s e keep
    constructor <;> apply mem_map_of_mem <;> simp [collapsed,onEnds,h₁,h₂]
  | inr z =>
    obtain ⟨i,f⟩ := z
    have hit : i∈s := by simpa using hz
    exact ⟨port_mem hit _,port_mem hit _⟩

theorem TreeRow.packet_nonempty (s : Finset (Fin r.stationCount)) : (r.packetVertices s).Nonempty :=
  ⟨r.vertex (.inl none),mem_map_of_mem _ (by simp)⟩

theorem TreeRow.packet_euler (s : Finset (Fin r.stationCount)) (ne : s.Nonempty) :
    (∑ i∈s,r.stationRank i)+(s.card-1) ≤ (r.packetEdges s).card+1-(r.packetVertices s).card := by
  have ht := r.hull_size s ne
  have count := card_pos.mpr ne
  have per (i : Fin r.stationCount) : r.privateEdges i=r.stationRank i+(r.privateVertices i+1) := by
    have := r.station_size i
    dsimp [TreeRow.stationRank]; omega
  simp only [TreeRow.packetEdges,TreeRow.packetVertices,card_map,card_disjSum,card_sigma,card_univ,
    Fintype.card_fin,card_insertNone]
  simp_rw [per]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  omega

def TreeRow.pieces (s : Finset (Fin r.stationCount)) :=
  decomposeSet G (r.packetEdges s) (r.packetVertices s) (r.packet_inside s) (r.packet_nonempty s)

theorem TreeRow.pieces_spec (s : Finset (Fin r.stationCount)) (ne : s.Nonempty) :
    Separate G (r.pieces s) ∧ (∀ p∈r.pieces s,edges G p ⊆ r.packetEdges s) ∧
    (∑ i∈s,r.stationRank i)+(s.card-1) ≤ ∑ p∈r.pieces s,pieceRank G p := by
  obtain ⟨ds,inside,lower⟩ := decomposition_bounds G (r.packetEdges s) (r.packetVertices s) (r.packet_inside s) (r.packet_nonempty s)
  exact ⟨ds,inside,(r.packet_euler s ne).trans lower⟩

theorem TreeRow.packet_disjoint {s t : Finset (Fin r.stationCount)} (dis : Disjoint s t)
    (trees : Disjoint (hull r.simpleTree r.isTree r.site s) (hull r.simpleTree r.isTree r.site t)) :
    Disjoint (r.packetEdges s) (r.packetEdges t) := by
  apply disjoint_left.mpr
  intro e hs hx
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hs
  have hz' := mem_map.mp hx
  obtain ⟨y,hy,same⟩ := hz'
  obtain rfl : y=z := r.edge.injective same
  cases y with
  | inl a =>
    have a₁ : a∈r.keptTree s := by simpa using hz
    have a₂ : a∈r.keptTree t := by simpa using hy
    exact disjoint_left.mp trees (mem_filter.mp a₁).2 (mem_filter.mp a₂).2
  | inr z =>
    rcases z with ⟨i,f⟩
    exact disjoint_left.mp dis (by simpa using hz : i ∈ s) (by simpa using hy : i ∈ t)

end
end DistinctCycleLengths.Stations
