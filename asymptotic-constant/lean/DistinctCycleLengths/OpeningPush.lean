module
public import DistinctCycleLengths.OpeningRosterSum
public import DistinctCycleLengths.StructureStationRetention
public import DistinctCycleLengths.StructureNetworkOpening

/-! Sending each edge group along a labelled subgraph embedding
preserves the output rank, the owner and the cycle lift. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees NetworkBudget
open scoped Classical
variable {m n a b K : ℕ} {G : Edges m n} {H : Edges a b} {r : RankList}
variable (L : EndpointEmbedding G H)
def RowOpening.push (s : RowOpening G) : RowOpening H where
  rows := s.rows
  edges := s.edges
  verts := s.verts
  graph := s.graph
  decoration := s.decoration
  connected := s.connected
  group i e := (s.group i e).map L.edge
  nonempty i e := (s.nonempty i e).map
  separate _ _ ne := (disjoint_map _).mpr (s.separate _ _ ne)
  cycles i c hc := by
    have lift := cycle_embedding _ _ L.edge L.vertex L.incidence ((mem_cycles_iff _ _).mp (s.cycles i c hc))
    apply (mem_cycles_iff _ _).mpr
    convert lift using 1
    ext x
    simp only [mem_biUnion,mem_map]
    constructor
    · rintro ⟨j,hj,e,he,rfl⟩
      exact ⟨e,⟨j,hj,he⟩,rfl⟩
    · rintro ⟨e,⟨j,hj,he⟩,rfl⟩
      exact ⟨j,hj,e,he,rfl⟩

def RowPacket.push (s : RowPacket G r K) : RowPacket H r K :=
  ⟨s.output.push L,s.owner,s.below,s.retained,s.charge⟩

theorem pushed_apart {c d : ℕ} {F : Edges c d} {q : RankList}
    (M : EndpointEmbedding F H) (apart : ∀ i j,L.edge i≠M.edge j)
    (s : RowPacket G r K) (t : RowPacket F q K) (i : s.output.Label) (j : t.output.Label) :
    Disjoint ((s.push L).output.group i.1 i.2) ((t.push M).output.group j.1 j.2) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,_,rfl⟩ := mem_map.mp hx
  obtain ⟨f,_,eq⟩ := mem_map.mp hy
  exact apart e f eq.symm

def EmbeddedTree.self (t : EmbeddedTree G) : EmbeddedTree t.graph where
  m := t.m
  n := t.n
  graph := t.graph
  row := t.row
  connected := t.connected
  edge := Function.Embedding.refl _
  vertex := Function.Embedding.refl _
  ends _ := Or.inl rfl
  loopless := t.loopless
  marked := t.marked

def EmbeddedTree.into (t : EmbeddedTree G) : EndpointEmbedding t.graph G :=
  ⟨t.edge,t.vertex,t.ends⟩

def EmbeddedTree.networkInto (t : EmbeddedTree G) (i : Fin t.row.stationCount) :
    EndpointEmbedding (networkGraph (t.net i)) G := by
  let v := Fintype.equivFin (External (Fin (t.net i).insideCount))
  let A : EndpointIso (t.net i).graph (networkGraph (t.net i)) :=
    ⟨Equiv.refl _,v,fun _ => rfl⟩
  exact A.symm.embedding.trans (t.netEmbedding i)

end DistinctCycleLengths.Structure
end
