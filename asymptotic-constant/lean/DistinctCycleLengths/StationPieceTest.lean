module
public import DistinctCycleLengths.StationMixedBudget
public import DistinctCycleLengths.StationPrivateRank

/-! Testing the encoded cyclic blocks of an ordinary packet on their actual edges. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Stations
open Finset Mesh Mesh.Subdivision Mesh.EarCount Mesh.Cutoff Mesh.BlockSplit RigidApex TwoTrees Filter
open scoped Classical Topology
variable {m n : ℕ} {G : Edges m n} (r : TreeRow G)

def TreeRow.pieceLabel (p : Mesh.Cutoff.Piece G) : Fin p.val.1.card ↪ OutE (Fin r.treeEdges) (fun i => Fin (r.privateEdges i)) :=
  (edgeEmbedding (edges G p)).trans r.edge.symm.toEmbedding

theorem TreeRow.stationEdges_iff (i : Fin r.stationCount) (e : Fin m) :
    e∈r.stationEdges i ↔ belongs i (r.edge.symm e) := by
  obtain ⟨a,rfl⟩ := r.edge.surjective e
  cases a with
  | inl a => simp [TreeRow.stationEdges,TreeRow.privateLabel,putEdge,belongs]
  | inr z =>
    obtain ⟨j,b⟩ := z
    by_cases same : j=i
    · subst j
      simp [TreeRow.stationEdges,TreeRow.privateLabel,putEdge,belongs]
    · simp [TreeRow.stationEdges,TreeRow.privateLabel,putEdge,belongs,same,Ne.symm same]

theorem TreeRow.site_of_packet {sites : Finset (Fin r.stationCount)} {e : Fin m}
    (inside : e∈r.packetEdges sites) {i : Fin r.stationCount} (src : belongs i (r.edge.symm e)) : i∈sites := by
  obtain ⟨z,hz,rfl⟩ := mem_map.mp inside
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at src
  cases z with
  | inl a => exact src.elim
  | inr z =>
    obtain ⟨j,b⟩ := z
    have eq : j=i := src
    simpa [eq] using hz

theorem TreeRow.mixed_piece {p : Mesh.Cutoff.Piece G} {sites : Finset (Fin r.stationCount)}
    (inside : edges G p ⊆ r.packetEdges sites) (mixed : ∀ i, ¬edges G p ⊆ r.stationEdges i) :
    MixedPacket r (encoded G p.property.2.1) (r.pieceLabel p) sites := by
  let A := p.val.1
  have mem (e : Fin A.card) : edgeEmbedding A e ∈ A := (A.equivFin.symm e).property
  refine ⟨encoded_block G p.property.2.1 p.property.2.2,?_,?_,?_⟩
  · intro c hc
    have actual := (mem_cycles_iff G _).mp (encoded_cycle G p.property.2.1 hc)
    apply (abstract_circuit_iff ..).mpr
    apply reflect_cycle _ G r.edge.toEmbedding r.vertex.toEmbedding r.incidence
    have eq : (c.map (r.pieceLabel p)).map r.edge.toEmbedding=c.map (edgeEmbedding A) := by
      rw [Finset.map_map]
      congr 1
      apply Function.Embedding.ext
      intro e
      exact r.edge.apply_symm_apply ((edgeEmbedding A) e)
    rwa [eq]
  · intro e i hi
    exact r.site_of_packet (inside (mem e)) hi
  · intro i
    obtain ⟨a,ha,no⟩ := not_subset.mp (mixed i)
    let v : ↥A := ⟨a,ha⟩
    use A.equivFin v
    change ¬belongs i (r.edge.symm (edgeEmbedding A (A.equivFin v)))
    have eq : edgeEmbedding A (A.equivFin v)=a := by simp [edgeEmbedding,v]
    rwa [eq,←r.stationEdges_iff]

end DistinctCycleLengths.Stations
end
