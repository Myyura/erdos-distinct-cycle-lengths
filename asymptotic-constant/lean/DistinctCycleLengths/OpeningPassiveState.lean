module
public import DistinctCycleLengths.OpeningPassivePieces

/-! A parallel wedge or a unary extension spends only the charges
already assigned to its selected child subtrees. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} {Z : Frame ρ Q.nets x} {J : Type} [Fintype J] {child : J ↪ Fin Z.d}
variable {p : (j : J)→State Q U scale (ChildNode Z child j)} (t : PassivePlan Z child p)

def PassivePlan.state (rank : (Q.nets x).rank+1 ≤ ∑j,((Z.next (child j)).rank+1)) : State Q U scale x := by
  have edge (j : J) := (Z.child (child j)).property
  have owner (a : t.pieces.Slot) := t.slot_owner a
  refine ⟨t.pieces,t.separation,?_,?_,?_,?_,?_⟩
  · intro a b same
    apply t.slotIndex.injective
    rw [owner,owner] at same
    generalize t.slotIndex a=aa at same ⊢
    generalize t.slotIndex b=bb at same ⊢
    obtain ⟨i,a⟩ := aa; obtain ⟨j,b⟩ := bb
    have right := (p j).desc b
    have hit := same_child Q (edge i) (edge j) ((p i).desc a) (same.symm ▸ right)
    obtain rfl : i=j := child.injective (Z.child.injective (Subtype.ext hit))
    exact congrArg (Sigma.mk i) ((p i).injection same)
  · intro a
    rw [owner]
    let j := (t.slotIndex a).1
    exact (Below.next (.self) (mem_filter.mp (edge j)).2).trans ((p j).desc _)
  · intro a; rw [owner]; exact (p _).permitted _
  · intro a; rw [owner]; exact (p _).small _
  · let fee (j : Fin Z.d) := ∑ y∈below (ρ:=ρ) (Z.child j).val,localFee Q U y
    have chosen : (∑ j,fee (child j))≤∑ i,fee i := by
      have h := sum_le_sum_of_subset (f:=fee) (subset_univ (univ.image child))
      rwa [sum_image (fun _ _ _ _ eq => child.injective eq)] at h
    have whole : (∑ i,fee i) ≤ ∑y∈below (ρ:=ρ) x,localFee Q U y := by
      rw [subtree_sum Q _ x]
      apply (le_add_of_nonneg_left (Nat.zero_le _)).trans_eq'
      rw [←Z.sum_children]
    have all := sum_le_sum (s:=univ) (fun j _ => (p j).bound)
    change (∑j,((Z.next (child j)).rank+1)) ≤ ∑j,((p j).toPieces.credit+scale*fee (child j)) at all
    rw [sum_add_distrib (f:=fun j => (p j).toPieces.credit) (g:=fun j => scale*fee (child j)),←mul_sum,←t.credit] at all
    exact (rank.trans all).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (chosen.trans whole)) _)

end DistinctCycleLengths.Structure.NetworkRecursion
end
