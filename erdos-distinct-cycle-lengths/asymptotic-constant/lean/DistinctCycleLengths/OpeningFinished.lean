module
public import DistinctCycleLengths.OpeningRootOutput

/-! Closing the live piece costs at most one unit of credit. The
surviving owners at the root give a network opening on original labels. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U scale : ℕ}
theorem Pieces.finish_cost (p : Pieces Q x) :
    p.credit≤(∑ j : p.Kept, p.contribution j.val)+1 := by
  let h (j : Option p.rows) := Nonempty (p.spine j).I
  have full : (∑ j : {j // h j},p.contribution j.val)=∑ j,p.contribution j := by
    rw [←Finset.sum_subtype (univ.filter h) (by simp) (fun j => p.contribution j)]
    apply sum_subset (subset_univ _)
    intro j _ hj
    let : IsEmpty (p.spine j).I := not_nonempty_iff.mp (fun a => hj (mem_filter.mpr ⟨mem_univ _,a⟩))
    simp [contribution,StationSpine.credit]
  rw [show (∑ j : p.Kept,p.contribution j.val)=_ from full,Fintype.sum_option]
  unfold credit contribution
  omega

def State.rootOutput {N : Network} (R : Realization N)
    (S : State R.diagram U scale R.tree.root) : NodeOpening R U (scale:ℝ) := by
  cases R with
  | mk α tree net eq =>
    subst N
    let O := Pieces.output S
    let owner : O.Entry ↪ α := (Pieces.slots S).trans ⟨S.toPieces.owner,S.injection⟩
    refine ⟨O,owner,fun a => S.permitted _,fun a => S.small _,fun a => (Pieces.entry_rank S a).le,?_⟩
    have bound := S.bound
    change (net.nets tree.root).rank+1 ≤ S.credit+scale*(∑y∈below (ρ:=tree) tree.root,localFee net U y) at bound
    have credit : S.credit≤O.rowRank+1 := Pieces.result_rank S
    have total := local_sum net U
    have sub : (∑ y∈below (ρ:=tree) tree.root,localFee net U y) ≤ ∑ y,localFee net U y := sum_le_sum_of_subset (subset_univ _)
    have fee := Nat.mul_le_mul_left scale (sub.trans (show (∑y, localFee net U y)≤bill net U by omega))
    have rank : (net.nets tree.root).rank≤O.rowRank+scale*bill net U := by omega
    have cast := (Nat.cast_le (α:=ℝ)).mpr rank
    push_cast at cast
    change ((net.nets tree.root).rank:ℝ)-(O.rowRank:ℝ)≤(scale:ℝ)*(bill net U:ℝ)
    linarith

end DistinctCycleLengths.Structure.NetworkRecursion
