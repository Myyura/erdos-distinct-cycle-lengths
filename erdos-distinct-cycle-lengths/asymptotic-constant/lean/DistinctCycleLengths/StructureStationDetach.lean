module
public import DistinctCycleLengths.StructureEmbeddedTree
public import DistinctCycleLengths.StationEuler
public import DistinctCycleLengths.StationBoundary
public import DistinctCycleLengths.RootedNetworkModel

/-! Separating selected private stations from an embedded tree. A retained
subtree and the detached networks use pairwise disjoint original edge labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset TwoTrees Mesh Mesh.Subdivision RigidApex Stations NetworkBudget
open scoped Classical
variable {E V F X H Z : Type*}
structure EndpointEmbedding (g : E→V×V) (h : F→X×X) where
  edge : E ↪ F
  vertex : V ↪ X
  incidence : ∀ e,SameEnds (onEnds vertex (g e)) (h (edge e))

def EndpointIso.embedding {g : E→V×V} {h : F→X×X} (l : EndpointIso g h) : EndpointEmbedding g h :=
  ⟨l.edge.toEmbedding,l.vertex.toEmbedding,fun e => Or.inl (l.incidence e)⟩

def EndpointEmbedding.trans {g : E→V×V} {h : F→X×X} {k : H→Z×Z}
    (l : EndpointEmbedding g h) (r : EndpointEmbedding h k) : EndpointEmbedding g k where
  edge := l.edge.trans r.edge
  vertex := l.vertex.trans r.vertex
  incidence a := by
    rcases l.incidence a with la|la <;> rcases r.incidence (l.edge a) with ra|ra
    · exact Or.inl ((congrArg (onEnds r.vertex) la).trans ra)
    · exact Or.inr ((congrArg (onEnds r.vertex) la).trans ra)
    · exact Or.inr ((congrArg (onEnds r.vertex) la).trans (congrArg Prod.swap ra))
    · exact Or.inl ((congrArg (onEnds r.vertex) la).trans (congrArg Prod.swap ra))

variable {m n : ℕ} {G : Edges m n} (t : EmbeddedTree G)
def EmbeddedTree.modelEmbedding : EndpointEmbedding (collapsed t.row.tree t.row.site t.row.station) G :=
  (EndpointIso.embedding (⟨t.row.edge,t.row.vertex,fun e => (t.row.incidence e).symm⟩ :
    EndpointIso _ t.graph)).trans ⟨t.edge,t.vertex,t.ends⟩

def EmbeddedTree.net (i : Fin t.row.stationCount) : Network :=
  ⟨_,_,t.row.station i,t.row.networkConnected i,t.loopless i,t.marked i⟩

def EmbeddedTree.netEmbedding (i : Fin t.row.stationCount) : EndpointEmbedding (t.net i).graph G := by
  refine EndpointEmbedding.trans ?_ t.modelEmbedding
  let v := outPort (W:=fun j => Fin (t.row.privateVertices j)) t.row.site i
  have vi : Function.Injective v := by
    rintro ((_ | _)|a) ((_ | _)|b) eq <;> simp_all [v,outPort]
  exact ⟨putEdge (B:=fun j => Fin (t.row.privateEdges j)) i,⟨v,vi⟩,fun _ => Or.inl rfl⟩

variable {A I : Type*} {B W : I→Type*}
variable (tree : A→V×V) (site : I→V) (N : (i:I)→B i→External (W i) × External (W i))

def restrictStations (L : Finset I) : EndpointEmbedding
    (collapsed tree (fun j : ↥L => site j.val) (fun j => N j.val)) (collapsed tree site N) where
  edge := Function.Embedding.sumMap (Function.Embedding.refl _)
    ⟨fun z => ⟨z.1.val,z.2⟩,by rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ eq; simpa using eq⟩
  vertex := Function.Embedding.sumMap (Function.Embedding.refl _)
    ⟨fun z => ⟨z.1.val,z.2⟩,by rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ eq; simpa using eq⟩
  incidence e := by
    left
    rcases e with a|⟨i,b⟩
    · rfl
    · have port (z : External (W i.val)) :
          (Sum.map id (fun z : (j : ↥L) × W j.val => (⟨z.1.val,z.2⟩ : (i : I) × W i)))
            (outPort (fun j : ↥L => site j.val) i z) = outPort site i.val z := by
        rcases z with (_|_)|z <;> rfl
      exact Prod.ext (port (N i.val b).1) (port (N i.val b).2)

include tree N in
theorem whole_collapsed [Nonempty I] (ct : Whole tree) (cn : ∀i,Whole (N i)) : Whole (collapsed tree site N) := by
  refine ⟨⟨.inl none,trivial⟩,?_⟩
  intro c align
  have fiber (i : I) (x y : External (W i)) : c (outPort site i x)=c (outPort site i y) :=
    (cn i).2 (fun z => c (outPort site i z)) (fun b _ _ _ => align (.inr ⟨i,b⟩) trivial trivial trivial) x trivial y trivial
  let i : I := Classical.choice inferInstance
  have spine (z : V) : c (.inl (some z))=c (.inl none) :=
    (ct.2 (fun v => c (.inl (some v))) (fun e _ _ _ => align (.inl e) trivial trivial trivial)
      z trivial (site i) trivial).trans (fiber i (.inl false) (.inl true))
  have anchor (z) : c z = c (.inl none) := by
    rcases z with (_|z)|⟨j,w⟩
    · rfl
    · exact spine z
    · exact fiber j (.inr w) (.inl true)
  exact fun u _ v _ => (anchor u).trans (anchor v).symm

end DistinctCycleLengths.Structure
