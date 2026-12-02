module
public import DistinctCycleLengths.RootedLocalIso
public import DistinctCycleLengths.StructureCentroidView

/-! A parallel, series or rigid skeleton with parsed children gives a
rooted decomposition of the expanded graph, in its original labels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X] {u v : X} {g : I→X×X}

structure Presented {I X : Type} (g : I→X×X) (u v : X) where
  d : ℕ
  n : ℕ
  skeleton : Edges d n
  a : Fin n
  b : Fin n
  shape : Shape skeleton a b
  iso : EndpointIso skeleton g
  first : iso.vertex a=u
  last : iso.vertex b=v

variable {A W : I→Type} [∀ i,Fintype (A i)] [∀ i,Fintype (W i)]
variable {M : (i : I)→A i→External (W i)×External (W i)}
variable (T : (i : I)→Parsed (M i) (.inl false) (.inl true))
variable (Z : Presented g u v)

include T in
omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Fintype (W i)] in
theorem Parsed.whole (i : I) : Whole (M i) := (T i).iso.whole (T i).net.connected

include T in
omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,Fintype (W i)] in
theorem Parsed.noloop (i : I) (e : A i) : (M i e).1≠(M i e).2 := by
  obtain ⟨e,rfl⟩ := (T i).iso.edge.surjective e
  rw [←(T i).iso.incidence]
  exact (T i).iso.vertex.injective.ne ((T i).net.loopless e)

include T in
omit [Fintype I] in
theorem Parsed.closed (i : I) : BiconnectedOn (markedClosure (M i) (.inl false) (.inl true)) univ univ := by
  have h := ((T i).iso.mark (.inl false) (.inl true)).bi (T i).net.closed
  rwa [(T i).first,(T i).last] at h

def Presented.parse (ne : u≠v) (hc : Whole g) (nl : ∀e,(g e).1≠(g e).2)
    (bi : BiconnectedOn (markedClosure g u v) univ univ) :
    Parsed (expand g M) (.inl u) (.inl v) := by
  let P := PoleLabels.ofDistinct (Sum.inl u : X ⊕ Private W) (.inl v) (Sum.inl_injective.ne ne)
  let target := expand g M
  have connected := expand_connected g M hc (Parsed.whole T)
  have noLoops (e : Private A) : (target e).1≠(target e).2 :=
    (port_injective g e.1 (nl _)).ne (Parsed.noloop T _ _)
  have closed := marked_expansion_closed g M u v ne nl bi (marked_edge_connected _ ne hc bi)
    (Parsed.whole T) (Parsed.closed T)
  let N := P.pack target connected noLoops closed
  let child i := (T (Z.iso.edge i)).net
  let h := (Z.iso.expand (fun i => (T i).net.graph)).trans (Parsed.expandIso g T)
  let L := h.trans (P.iso target).symm
  have pin (x : Fin Z.n) : L.vertex (.inl x)=P.labels.symm (.inl (Z.iso.vertex x)) := rfl
  let core : NodeCore N child := {
    n := Z.n
    graph := Z.skeleton
    left := Z.a
    right := Z.b
    distinct := fun e => ne (Z.first.symm.trans ((congrArg _ e).trans Z.last))
    shape := Z.shape
    expansion := L
    first := (pin Z.a).trans (P.labels.symm_apply_eq.mpr ((congrArg Sum.inl Z.first).trans P.first.symm))
    last := (pin Z.b).trans (P.labels.symm_apply_eq.mpr ((congrArg Sum.inl Z.last).trans P.last.symm)) }
  exact ⟨N,Realization.graft (fun i => (T (Z.iso.edge i)).realization) core,P.iso target,P.first,P.last⟩

end DistinctCycleLengths.NetworkBudget
end
