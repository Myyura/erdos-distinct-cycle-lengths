module
public import DistinctCycleLengths.OpeningPassiveState
public import DistinctCycleLengths.OpeningFramePush

/-! Returning the open and closed rows along an actual frame expansion.
The edge map is the frame's original edge bijection. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} (Z : Frame ρ Q.nets x)
variable {E W : Type*} {g : E→W×W} {a b : W}

def pushOpen (T : OpenTransfer g a b (Expanded Z) (.inl Z.left) (.inl Z.right)) :
    OpenTransfer g a b (Q.nets x).graph (.inl false) (.inl true) :=
  (T.trans (Z.expansion.embedding.openTransfer (.inl Z.left) (.inl Z.right))).retarget Z.first Z.last

theorem pushOpen_hit (T : OpenTransfer g a b (Expanded Z) (.inl Z.left) (.inl Z.right)) (i) (e : Raw Z) :
    Z.expansion.edge e∈(pushOpen Z T).group i ↔ e∈T.group i := pushExpanded_hit_iff Z T.close i e

variable {J : Type} [Fintype J] (child : J ↪ Fin Z.d) (p : (j : J)→State Q U scale (ChildNode Z child j))

def passivePlan (spine : StationSpine (P:=V)) (index : spine.I ≃ ((j:J) × ((p j).spine none).I))
    (owner : ∀a,spine.owner a=((p (index a).1).spine none).owner (index a).2)
    (nl : ∀j,(Z.graph (child j)).1≠(Z.graph (child j)).2)
    (T : OpenTransfer (spine.asNetwork Q.nets) (.inl false) (.inl true) (Expanded Z) (.inl Z.left) (.inl Z.right))
    (use : ∀j e b,(⟨child j,b⟩:Raw Z)∈T.group e → ∃a,b∈(p j).live.group a) :
    PassivePlan Z child p where
  spine := spine
  index := index
  owner := owner
  live := pushOpen Z T
  source j e b h := use j e b ((pushOpen_hit Z T _ _).mp h)
  closed j r := pushChild Z (child j) (nl j) ((p j).closed r)
  closed_source j r a z := by
    rw [pushChild_group]
    simp only [mem_map,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

end DistinctCycleLengths.Structure.NetworkRecursion
end
