module
public import DistinctCycleLengths.StructureUnaryTransfer
public import DistinctCycleLengths.StructureParallelTransfer

/-! Initial, empty, and unary pieces of the reconstruction of rooted
expressions. All terminal identifications are explicit. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount Stations NetworkBudget
open scoped Classical
namespace StationSpine
variable {P : Type} (N : P→Network)

def initialTransfer (a : P) : OpenTransfer ((initial a).asNetwork N) (.inl false) (.inl true)
    (N a).graph (.inl false) (.inl true) := by
  let g := initial a
  let iso := (g.networkIso N).symm.trans (loneIso (fun _ : Unit => (N a).graph) ())
  exact iso.embedding.openTransfer (.inl false) (.inl true)

def vacant (H : Network) : OpenTransfer ((hole (P:=P)).asNetwork N) (.inl false) (.inl true)
    H.graph (.inl false) (.inl true) := by
  have no (e : OutE (hole (P:=P)).A ((hole (P:=P)).privateEdges N)) : False := by
    rcases e with e|⟨i,_⟩
    · exact nomatch e
    · exact nomatch i
  let gr (e : OutE (hole (P:=P)).A ((hole (P:=P)).privateEdges N)) : Finset (Fin H.edgeCount) := (no e).elim
  have empty (s : Finset (OutE (hole (P:=P)).A ((hole (P:=P)).privateEdges N))) : s=∅ :=
    eq_empty_iff_forall_notMem.mpr fun e _ => no e
  refine ⟨gr,fun e => (no e).elim,fun e => (no e).elim,?_,?_⟩
  · intro s p f
    obtain rfl := empty s
    have z := f Pole
    have pp : p=0 := by simpa [Pole,moment] using z.symm
    simp [pp,Flow,moment]
  · intro s t p sub f
    obtain rfl := empty s
    have eq : t=∅ := by simpa using sub
    subst t
    have pp : p=0 := by simpa [Pole,moment] using (f Pole).symm
    exact ⟨∅,Subset.rfl,by simp,by simp [pp,Flow,moment]⟩

variable {d n : ℕ} (S : StationSpine (P:=P)) (C : Fin d→Network)
variable {base : Mesh.Edges d n} {left right : Fin n}
def unary_transfer (i : Fin d) (other : ∃j,j≠i) (xy : left≠right) (chain : PathSet base left right univ)
    (active : OpenTransfer (S.asNetwork N) (.inl false) (.inl true) (C i).graph (.inl false) (.inl true))
    (R : (j:Fin d)→Finset (Fin (C j).edgeCount))
    (routes : ∀ j,j≠i → PathSet (C j).graph (.inl false) (.inl true) (R j)) :
    OpenTransfer (S.extend.asNetwork N) (.inl false) (.inl true) (expand base (fun j => (C j).graph)) (.inl left) (.inl right) := by
  let orig := S.networkIso N
  let parent := (S.extend.networkIso N).symm.trans (stemIso N S)
  let o := orig.embedding.openTransfer (.inl (some S.root)) (.inl none)
  have leftEnd : orig.embedding.vertex (.inl (some S.root))=.inl false := by simp [orig,EndpointIso.embedding,networkIso,poleEncoding]
  let raw := (o.retarget leftEnd rfl).trans active
  let stem := unaryTransfer (fun j => (C j).graph) i other xy chain raw R routes
  exact (parent.embedding.openTransfer (.inl false) (.inl true)).trans stem

end StationSpine
end DistinctCycleLengths.Structure
