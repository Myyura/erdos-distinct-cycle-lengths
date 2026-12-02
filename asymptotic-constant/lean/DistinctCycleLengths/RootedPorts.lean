module
public import DistinctCycleLengths.RootedGraft
public import DistinctCycleLengths.StructureComposeValidity

/-! Finite two-terminal networks with arbitrary edge and vertex labels.
Both pole assignments and every incidence are retained by the normalization. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.NetworkBudget
open Finset RigidApex Structure TwoTrees Mesh Mesh.Subdivision
open scoped Classical

structure PoleLabels {V : Type} (u v : V) where
  privateCount : ℕ
  labels : External (Fin privateCount) ≃ V
  first : labels (.inl false)=u
  last : labels (.inl true)=v

def PoleLabels.ofDistinct {V : Type} [Fintype V] (u v : V) (ne : u≠v) : PoleLabels u v := by
  let W := {w : V // w≠u ∧ w≠v}
  let dec : External W → V
    | .inl false => u | .inl true => v | .inr z => z.val
  let enc (z : V) : External W :=
    if hu : z=u then .inl false else if hv : z=v then .inl true else .inr ⟨z,hu,hv⟩
  let q : External W ≃ V := {
    toFun := dec
    invFun := enc
    left_inv := by
      rintro (b|z)
      · cases b <;> simp [enc,dec,ne.symm]
      · simp [enc,dec,z.property.1,z.property.2]
    right_inv := by
      intro z
      unfold enc
      split
      · next h => exact h.symm
      · split
        · next h => exact h.symm
        · rfl }
  exact ⟨Fintype.card W,(Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin W).symm).trans q,rfl,rfl⟩

variable {E V : Type} [Fintype E] [Fintype V] {u v : V} (g : E→V×V) (P : PoleLabels u v)

def PoleLabels.graph := fun i : Fin (Fintype.card E) =>
  onEnds P.labels.symm (g ((Fintype.equivFin E).symm i))

def PoleLabels.iso : EndpointIso (P.graph g) g where
  edge := (Fintype.equivFin E).symm
  vertex := P.labels
  incidence i := by simp [PoleLabels.graph,onEnds]

def PoleLabels.pack (hc : Whole g) (nl : ∀ i,(g i).1≠(g i).2)
    (bi : BiconnectedOn (markedClosure g u v) univ univ) : Network where
  edgeCount := Fintype.card E
  insideCount := P.privateCount
  graph := P.graph g
  connected := (P.iso g).symm.whole hc
  loopless i := P.labels.symm.injective.ne (nl _)
  closed := by
    have base := ((P.iso g).mark (.inl false) (.inl true)).symm.bi
    change BiconnectedOn (markedClosure g (P.labels (.inl false)) (P.labels (.inl true))) _ _ → _ at base
    exact base (by simpa only [P.first,P.last] using bi)

structure Parsed {E V : Type} (g : E→V×V) (u v : V) where
  net : Network
  realization : Realization net
  iso : EndpointIso net.graph g
  first : iso.vertex (.inl false)=u
  last : iso.vertex (.inl true)=v

variable {g}
def Parsed.transport {F X : Type} {h : F→X×X} {a b : X} (R : Parsed g u v)
    (L : EndpointIso g h) (hu : L.vertex u=a) (hv : L.vertex v=b) : Parsed h a b :=
  ⟨R.net,R.realization,R.iso.trans L,by simpa [EndpointIso.trans,R.first] using hu,
    by simpa [EndpointIso.trans,R.last] using hv⟩

def Parsed.single (hc : Whole g) (nl : ∀ i,(g i).1≠(g i).2)
    (bi : BiconnectedOn (markedClosure g u v) univ univ) (one : Fintype.card E=1)
    (ne : u≠v) : Parsed g u v := by
  let P := PoleLabels.ofDistinct u v ne
  let N := P.pack g hc nl bi
  exact ⟨N,Realization.leaf N one,P.iso g,P.first,P.last⟩

end DistinctCycleLengths.NetworkBudget
end
