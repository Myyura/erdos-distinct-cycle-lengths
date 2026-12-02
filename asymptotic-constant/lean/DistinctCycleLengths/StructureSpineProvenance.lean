module
public import DistinctCycleLengths.StructureRigidPiece

/-! Every edge group in a reconstructed spine can be traced to a child
of its frame. In a parallel composition all labels trace to a single
child; a unary extension can touch the active child only through its
own retained labels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
local instance (priority := 3000) provenanceDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
set_option maxHeartbeats 800000
variable {E V F X : Type*} {g : E→V×V} {h : F→X×X}
@[simp] theorem EndpointEmbedding.transfer_group (L : EndpointEmbedding g h) (u v : V) (e : E) :
    (L.openTransfer u v).group e={L.edge e} := rfl

@[simp] theorem CycleTransfer.group_close {u v : V} {x y : X} (L : OpenTransfer g u v h x y) (e : E) :
    L.close.group e=L.group e := rfl

namespace StationSpine
variable {P : Type} (N : P→Network)
variable {d n : ℕ} (A : Fin d→StationSpine (P:=P)) (C : Fin d→Network)
variable {base : Edges d n} {left right : Fin n}
set_option backward.isDefEq.respectTransparency false in
theorem parallel_source
    (each : ∀i,OpenTransfer ((A i).asNetwork N) (.inl false) (.inl true) (C i).graph (.inl false) (.inl true))
    (ne : left≠right) (ends : ∀i,SameEnds (base i) (left,right))
    (e) (i : Fin d) (b : Fin (C i).edgeCount)
    (hit : (⟨i,b⟩ : Private (fun i => Fin (C i).edgeCount)) ∈ (parallel_transfer N A C each ne ends).group e) :
    ∃ a,b∈(each i).group a := by
  let q := ((wedge A).networkIso N).symm.trans (wedgeIso N A)
  change _∈((({q.edge e} : Finset _).biUnion (expansionGroup _ _ each)).biUnion (fun j => {j})) at hit
  simp only [singleton_biUnion,mem_biUnion,mem_singleton] at hit
  obtain ⟨_,hit,rfl⟩ := hit
  generalize hq : q.edge e = pos at hit
  obtain ⟨j,a⟩ := pos
  obtain ⟨z,hz,eq⟩ := mem_map.mp hit
  obtain rfl : j=i := congrArg Sigma.fst eq
  obtain rfl : z=b := (Sigma.mk.inj_iff.mp eq).2 |> eq_of_heq
  exact ⟨a,hz⟩

variable (S : StationSpine (P:=P))
theorem unary_source (i : Fin d) (other : ∃j,j≠i) (xy : left≠right) (chain : PathSet base left right univ)
    (active : OpenTransfer (S.asNetwork N) (.inl false) (.inl true) (C i).graph (.inl false) (.inl true))
    (R : (j:Fin d)→Finset (Fin (C j).edgeCount))
    (routes : ∀j,j≠i→PathSet (C j).graph (.inl false) (.inl true) (R j))
    (e) (b : Fin (C i).edgeCount)
    (hit : (⟨i,b⟩ : Private (fun j => Fin (C j).edgeCount))∈(unary_transfer N S C i other xy chain active R routes).group e) :
    ∃a,b∈active.group a := by
  let : DecidableEq (Fin d) := Classical.decEq _
  let : DecidableEq (Fin (C i).edgeCount) := Classical.decEq _
  obtain ⟨pos,_,hp⟩ := mem_biUnion.mp hit
  cases pos with
  | none =>
    obtain ⟨outside,_⟩ := mem_sigma.mp hp
    exact False.elim ((mem_erase.mp outside).1 rfl)
  | some a =>
    obtain ⟨w,hw,eq⟩ := mem_map.mp hp
    obtain rfl : w=b := (Sigma.mk.inj_iff.mp eq).2 |> eq_of_heq
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp hw
    exact ⟨q,hq⟩

end StationSpine
end DistinctCycleLengths.Structure
