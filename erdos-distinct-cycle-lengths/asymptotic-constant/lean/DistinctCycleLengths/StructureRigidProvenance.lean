module
public import DistinctCycleLengths.StructureRigidPiece

/-! A transferred rigid-piece edge uses only source labels in the
corresponding child. This is uniform over the terminal path choices. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
local instance (priority := 3000) rigidProvenanceDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
variable {I J X Y : Type*} [Fintype I] {g : I→X×X} {h : J→Y×Y}
variable {D Z : J→Type*} [∀j,Fintype (D j)] (M : (j:J)→D j→External (Z j)×External (Z j))
theorem expansion_embedding_group (L : EndpointEmbedding g h) (u v : X) (i : I) (e : D (L.edge i)) :
    (L.expandTransfer M u v).group ⟨i,e⟩ = {⟨L.edge i,e⟩} := by
  change (({⟨i,e⟩} : Finset (Private (fun i => D (L.edge i)))).biUnion (fun a => {a})).biUnion
    (fun x => {(⟨L.edge x.1,x.2⟩ : Private D)}) = _
  simp

namespace StationSpine
variable {P J V : Type} [Fintype J] (N : P→Network) (S : StationSpine (P:=P))
variable {g : J→V×V} (L : EndpointEmbedding S.skeleton g) (C : J→Network)
variable (same : ∀ i,C (L.edge (.inr i))=N (S.owner i))
variable (path : (a : S.A)→Finset (Fin (C (L.edge (.inl a))).edgeCount))
variable (works : ∀a,PathSet (C (L.edge (.inl a))).graph (.inl false) (.inl true) (path a))

def indexOf : OutE S.A (S.privateEdges N)→S.A⊕S.I | .inl a => .inl a | .inr z => .inr z.1

omit [Fintype J] in
theorem rigid_source (e) (b : Private (fun j => Fin (C j).edgeCount))
    (hit : b ∈ (rigidPiece N S L C same path works).group e) : b.1=L.edge (S.indexOf N e) := by
  let E := (S.networkIso N).symm.trans (S.asExpansion N)
  let ch := S.rigidChild N L C same path works
  let a := OpenTransfer.expand S.skeleton _ _ ch none none
  let map := L.expandTransfer (fun j => (C j).graph) none none
  change b∈(({E.edge e}:Finset _).biUnion a.group).biUnion map.group at hit
  rw [singleton_biUnion] at hit
  obtain ⟨⟨j,c⟩,hc,hm⟩ := mem_biUnion.mp hit
  rw [show map.group ⟨j,c⟩ = _ from expansion_embedding_group (fun i => (C i).graph) L none none j c] at hm
  obtain rfl := mem_singleton.mp hm
  obtain ⟨t,_,eq⟩ := mem_map.mp hc
  have q : (E.edge e).1=j := congrArg Sigma.fst eq
  change L.edge j=L.edge _
  rw [←q]
  rcases e with t|⟨k,b⟩ <;> rfl

end StationSpine
end DistinctCycleLengths.Structure
