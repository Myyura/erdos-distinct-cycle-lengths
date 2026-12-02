module
public import DistinctCycleLengths.StructureNetworkConnectivity

/-! Relabelling finite ordered endpoint pairs preserves all deletion cut
conditions and two-terminal closure. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.Subdivision
open scoped Classical
variable {E V F U H Z : Type*} {g : E → V × V} {h : F → U × U} {k : H → Z × Z}

structure EndpointIso (g : E → V × V) (h : F → U × U) where
  edge : E ≃ F
  vertex : V ≃ U
  incidence : ∀ e, onEnds vertex (g e) = h (edge e)

namespace EndpointIso
variable (L : EndpointIso g h)
def symm : EndpointIso h g where
  edge := L.edge.symm
  vertex := L.vertex.symm
  incidence e := by
    obtain ⟨e,rfl⟩ := L.edge.surjective e
    rw [←L.incidence]
    simp [onEnds]

def trans (R : EndpointIso h k) : EndpointIso g k where
  edge := L.edge.trans R.edge
  vertex := L.vertex.trans R.vertex
  incidence e := by
    rw [Equiv.trans_apply,←R.incidence,←L.incidence]
    rfl

theorem cut (ok : V → Prop) (enable : E → Prop) (conn : VertexConnected g ok enable) :
    VertexConnected h (ok ∘ L.vertex.symm) (enable ∘ L.edge.symm) := by
  obtain ⟨⟨v,hv⟩,old⟩ := conn
  refine ⟨⟨L.vertex v,by simpa using hv⟩,?_⟩
  intro c align x hx y hy
  obtain ⟨x,rfl⟩ := L.vertex.surjective x
  obtain ⟨y,rfl⟩ := L.vertex.surjective y
  apply old (c ∘ L.vertex) _ x (by simpa using hx) y (by simpa using hy)
  intro e he a b
  have t := align (L.edge e) (by simpa using he)
  rw [←L.incidence] at t
  exact t (by simpa [onEnds] using a) (by simpa [onEnds] using b)

include L in
theorem whole (conn : Whole g) : Whole h := L.cut _ _ conn

include L in
theorem bi [Fintype E] [Fintype F] [Fintype V] [Fintype U] (conn : BiconnectedOn g univ univ) :
    BiconnectedOn h univ univ := by
  intro z
  cases z with
  | none => simpa [alive,Whole] using L.whole (by simpa [Whole,alive] using conn none)
  | some x =>
    obtain ⟨x,rfl⟩ := L.vertex.surjective x
    have prior : afterDelete g x := by simpa [afterDelete,alive] using conn (some x)
    have toH := L.cut _ _ prior
    simpa [Function.comp_def,alive,Equiv.symm_apply_eq] using toH

def mark (u v : V) : EndpointIso (markedClosure g u v) (markedClosure h (L.vertex u) (L.vertex v)) where
  edge := L.edge.optionCongr
  vertex := L.vertex
  incidence
    | none => rfl
    | some e => L.incidence e

include L in
theorem rank_eq [Fintype E] [Fintype F] [Fintype V] [Fintype U] : labelledRank g = labelledRank h := by
  simp only [labelledRank,Fintype.card_congr L.edge,Fintype.card_congr L.vertex]

end EndpointIso
end DistinctCycleLengths.Structure
