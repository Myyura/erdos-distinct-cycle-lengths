module
public import DistinctCycleLengths.OpeningPassiveFrame

/-! Parallel composition retains all live spines, identifying their
roots and their opposite poles. All completed rows stay separate. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ} (Z : Frame ρ Q.nets x)

theorem parallel_rank_budget : (Q.nets x).rank+1 ≤ ∑ i,((Z.next i).rank+1) := by
  have size : 2≤Z.n := by
    have h := Fintype.one_lt_card_iff.mpr ⟨Z.left,Z.right,Z.distinct⟩
    simp only [Fintype.card_fin] at h
    omega
  have eq := Z.euler
  rw [←Z.sum_children] at eq
  simp only [labelledRank,Fintype.card_fin] at eq
  have cast : ((Q.nets x).rank:ℤ)+1 ≤ ∑ i,((Z.next i).rank:ℤ)+Z.d := by
    change ((Q.nets x).rank:ℤ)+1 ≤ (∑ i,((Q.nets (Z.child i).val).rank:ℤ))+Z.d
    omega
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast cast

def parallel_state (ends : ∀i,SameEnds (Z.graph i) (Z.left,Z.right))
    (p : (i:Fin Z.d)→State Q U scale (Z.child i).val) : State Q U scale x := by
  let child := Function.Embedding.refl (Fin Z.d)
  let A (i) := (p i).spine none
  let P := StationSpine.wedge A
  let raw := StationSpine.parallel_transfer Q.nets A Z.next (fun i => (p i).live) Z.distinct ends
  have nl (i) : (Z.graph i).1≠(Z.graph i).2 := by
    rcases ends i with h|h
    · simpa [h] using Z.distinct
    · simpa [h] using Z.distinct.symm
  let T := passivePlan Z child p P (Equiv.refl _) (fun _ => rfl) nl raw
    (fun j e b h => StationSpine.parallel_source Q.nets A Z.next (fun i => (p i).live) Z.distinct ends e j b h)
  exact T.state (parallel_rank_budget Z)

end DistinctCycleLengths.Structure.NetworkRecursion
end
