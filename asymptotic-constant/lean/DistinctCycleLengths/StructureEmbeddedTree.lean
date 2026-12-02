module
public import DistinctCycleLengths.StructureLabelledStation
public import DistinctCycleLengths.StructureRowOpening
public import DistinctCycleLengths.RigidCycleTransport

/-! An actual tree with private stations on a subset of the source edge labels.
Its cycle injection and total length bound are those of the associated opening. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees Mesh Mesh.Subdivision RigidApex Stations
open scoped Classical
structure EmbeddedTree {m₀ n₀ : ℕ} (G : Edges m₀ n₀) where
  m : ℕ
  n : ℕ
  graph : Edges m n
  row : TreeRow graph
  connected : Whole graph
  edge : Fin m ↪ Fin m₀
  vertex : Fin n ↪ Fin n₀
  ends : ∀ e,SameEnds (onEnds vertex (graph e)) (G (edge e))
  loopless : ∀ i e,(row.station i e).1 ≠ (row.station i e).2
  marked : ∀ i,BiconnectedOn (markedClosure (row.station i) (.inl false) (.inl true)) univ univ

variable {m n : ℕ} {G : Edges m n}
def EmbeddedTree.opening (t : EmbeddedTree G) : RowOpening G where
  rows := 1
  edges _ := t.m
  verts _ := t.n
  graph _ := t.graph
  decoration _ := .stations t.row
  connected _ := (cut_iff_vertex _ _).mpr (by simpa [Whole] using t.connected)
  group _ e := {t.edge e}
  nonempty _ _ := singleton_nonempty _
  separate := by
    rintro ⟨i,e⟩ ⟨j,f⟩ ne
    obtain rfl : i=j := Subsingleton.elim _ _
    simpa using fun eq => ne (congrArg (Sigma.mk i) (t.edge.injective eq))
  cycles := by
    intro _ c hc
    have h := cycle_embedding _ _ t.edge t.vertex t.ends ((mem_cycles_iff _ _).mp hc)
    have eq : c.biUnion (fun e => {t.edge e})=c.map t.edge := by ext; simp [eq_comm]
    exact eq.symm ▸ (mem_cycles_iff _ _).mpr h

variable {A V I : Type*} {B W : I→Type*}
variable {tree : A→V×V} {site : I→V}
variable {N : (i:I)→B i→External (W i) × External (W i)}

def LabelledTree.embed (l : LabelledTree tree site N)
    (conn : Whole (collapsed tree site N))
    (ei : OutE A B ↪ Fin m) (vi : OutV V W ↪ Fin n)
    (ends : ∀e,SameEnds (onEnds vi (collapsed tree site N e)) (G (ei e)))
    [∀i,Fintype (B i)] [∀i,Fintype (W i)]
    (nl : ∀i e,(N i e).1≠(N i e).2)
    (bi : ∀i,BiconnectedOn (markedClosure (N i) (.inl false) (.inl true)) univ univ) :
    EmbeddedTree G where
  m := l.m
  n := l.n
  graph := l.graph
  row := l.row
  connected := l.iso.whole conn
  edge := l.iso.edge.symm.toEmbedding.trans ei
  vertex := l.iso.vertex.symm.toEmbedding.trans vi
  ends e := by
    obtain ⟨a,rfl⟩ := l.iso.edge.surjective e
    simpa [←l.iso.incidence,onEnds] using ends a
  loopless j e := by
    obtain ⟨a,rfl⟩ := (l.networkIso j).edge.surjective e
    simpa [←(l.networkIso j).incidence,onEnds] using nl (l.index j) a
  marked j := by
    have h := ((l.networkIso j).mark (.inl false) (.inl true)).bi (bi (l.index j))
    simpa only [l.terminals] using h

end DistinctCycleLengths.Structure
