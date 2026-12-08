module
public import DistinctCycleLengths.OpeningRecursiveState
public import DistinctCycleLengths.StructureSpineProvenance

/-! Collecting the closed rows of children of a parallel or unary frame.
The live spine retains one copy of each retained child slot. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} (Z : Frame ρ Q.nets x) {J : Type} [Fintype J] (child : J ↪ Fin Z.d)
abbrev ChildNode (j : J) := (Z.child (child j)).val
variable (p : (j : J)→State Q U scale (ChildNode Z child j))

structure PassivePlan where
  spine : StationSpine (P:=V)
  index : spine.I ≃ ((j : J) × ((p j).spine none).I)
  owner : ∀a,spine.owner a = ((p (index a).1).spine none).owner (index a).2
  live : OpenTransfer (spine.asNetwork Q.nets) (.inl false) (.inl true) (Q.nets x).graph (.inl false) (.inl true)
  source : ∀ (j:J) e b,Z.expansion.edge ⟨child j,b⟩∈live.group e → ∃a,b∈(p j).live.group a
  closed : ∀ (j:J) r,CycleTransfer (((p j).spine (some r)).asNetwork Q.nets) (Q.nets x).graph
  closed_source : ∀(j:J) r a z,z∈(closed j r).group a ↔ ∃b∈((p j).closed r).group a,z=Z.expansion.edge ⟨child j,b⟩

namespace PassivePlan
variable {Z child p} (t : PassivePlan Z child p)
def pieces : Pieces Q x where
  rows := (j:J) × (p j).rows
  spine
    | none => t.spine
    | some ⟨j,r⟩ => (p j).spine (some r)
  filled r := (p r.1).filled r.2
  closed r := t.closed r.1 r.2
  live := t.live

def slotIndex : t.pieces.Slot ≃ ((j:J) × (p j).toPieces.Slot) where
  toFun
    | ⟨none,a⟩ => ⟨(t.index a).1,⟨none,(t.index a).2⟩⟩
    | ⟨some ⟨j,r⟩,a⟩ => ⟨j,⟨some r,a⟩⟩
  invFun
    | ⟨j,⟨none,a⟩⟩ => ⟨none,t.index.symm ⟨j,a⟩⟩
    | ⟨j,⟨some r,a⟩⟩ => ⟨some ⟨j,r⟩,a⟩
  left_inv := by rintro ⟨_|⟨j,r⟩,a⟩; exact congrArg (Sigma.mk none) (t.index.symm_apply_apply a); rfl
  right_inv := by
    rintro ⟨j,⟨_|r,a⟩⟩
    · have eq := t.index.apply_symm_apply (⟨j,a⟩ : (i:J) × ((p i).spine none).I)
      exact congrArg (fun z : (i:J) × ((p i).spine none).I => (⟨z.1,⟨none,z.2⟩⟩ : (i:J) × (p i).toPieces.Slot)) eq
    · rfl

theorem slot_owner (a : t.pieces.Slot) :
    t.pieces.owner a=(p (t.slotIndex a).1).toPieces.owner (t.slotIndex a).2 := by
  rcases a with ⟨_|⟨j,r⟩,a⟩
  · exact t.owner a
  · rfl

theorem credit : t.pieces.credit=∑ j,(p j).toPieces.credit := by
  have live : t.spine.credit Q.nets=∑j,((p j).spine none).credit Q.nets := by
    unfold StationSpine.credit
    simp_rw [t.owner]
    rw [←Fintype.sum_sigma']
    exact t.index.sum_comp (fun z => (Q.nets (((p z.1).spine none).owner z.2)).rank+1)
  change (∑ a : (j:J) × (p j).rows,(((p a.1).spine (some a.2)).credit Q.nets-1))+
    t.spine.credit Q.nets=_
  rw [Fintype.sum_sigma,live]
  exact sum_add_distrib.symm

theorem separation : ∀i j,i≠j → ∀a b,Disjoint ((t.pieces.circuit i).group a) ((t.pieces.circuit j).group b) := by
  have live_closed (j:J) (r : (p j).rows) (a b) : Disjoint (t.live.group a) ((t.closed j r).group b) := by
    apply disjoint_left.mpr
    intro z hz hr
    obtain ⟨c,hc,rfl⟩ := (t.closed_source _ _ _ _).mp hr
    obtain ⟨l,hl⟩ := t.source j _ _ hz
    exact disjoint_left.mp ((p j).separate none (some r) (by simp) l b) hl hc
  rintro (_|⟨i,s⟩) (_|⟨j,r⟩) ne a b
  · contradiction
  · exact live_closed j r a b
  · exact (live_closed i s b a).symm
  · apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨c,hc,ec⟩ := (t.closed_source _ _ _ _).mp hz
    obtain ⟨d,hd,ed⟩ := (t.closed_source _ _ _ _).mp hw
    have same := Z.expansion.edge.injective (ec.symm.trans ed)
    obtain rfl : i=j := child.injective (congrArg Sigma.fst same)
    obtain rfl : c=d := eq_of_heq (Sigma.mk.inj_iff.mp same).2
    have diff : (some s : Option (p i).rows)≠some r := fun eq => ne (congrArg some (congrArg (Sigma.mk i) (Option.some.inj eq)))
    exact disjoint_left.mp ((p i).separate _ _ diff a b) hc hd

end PassivePlan
end DistinctCycleLengths.Structure.NetworkRecursion
end
