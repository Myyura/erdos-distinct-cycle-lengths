module
public import DistinctCycleLengths.OpeningDescendants

/-! Per-node fees for recursive pruning. A child exceeding the station
threshold is charged once to its unique rigid parent. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset NetworkRoster RigidApex NetworkBudget
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)
def directCount (K : ℕ) (x : V) := ((children ρ x).filter (fun y => K<(Q.nets y).rank)).card
def localFee (U : ℕ) (x : V) :=
  (if charged ρ Q.data x ∧ U^2<(Q.nets x).rank then U+1 else 0) +
  (if x∈big Q U then 6*(Q.view x).stats.a+(off Q x).card else 0) +
  (if rigid Q x then directCount Q (U^2) x else 0)

theorem direct_sum (K : ℕ) : (∑ x with rigid Q x,directCount Q K x)=high Q (direct Q) K := by
  let test (x y : V) := if y∈children ρ x ∧ K<(Q.nets y).rank then 1 else 0
  have count (x : V) : directCount Q K x=∑ y,test x y := by
    change _ = ∑ y : V,if y∈children ρ x ∧ K<(Q.nets y).rank then 1 else 0
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    unfold directCount
    congr 1; ext; simp
  simp_rw [count]
  rw [sum_comm,high]
  apply Eq.trans (b:=∑ y : V,if direct Q y ∧ K<(Q.nets y).rank then 1 else 0) _ (by simp)
  apply sum_congr rfl
  intro y _
  by_cases yes : direct Q y ∧ K<(Q.nets y).rank
  · obtain ⟨⟨p,rp,mem⟩,heavy⟩ := yes
    rw [sum_eq_single p]
    · simp [test,mem,heavy,direct,show ∃x,rigid Q x ∧ y∈children ρ x from ⟨p,rp,mem⟩]
    · intro z _ ne
      have miss : y∉children ρ z := fun hz => ne (Option.some.inj ((mem_filter.mp hz).2.symm.trans (mem_filter.mp mem).2))
      simp [test,miss]
    · simp [rp]
  · simp only [yes,ite_false]
    apply sum_eq_zero
    intro x hx
    have deny : ¬(y∈children ρ x ∧ K<(Q.nets y).rank) := fun ⟨hc,hi⟩ =>
      yes ⟨⟨x,(mem_filter.mp hx).2,hc⟩,hi⟩
    simp [test,deny]

theorem local_sum (U : ℕ) : (∑ x,localFee Q U x)+1=bill Q U := by
  simp only [localFee,sum_add_distrib,←sum_filter]
  rw [direct_sum]
  change _=1+(U+1)*high Q (charged ρ Q.data) (U^2)+6*apexFees Q U+offFees Q U+high Q (direct Q) (U^2)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,filter_mem_eq_inter,univ_inter,←mul_sum]
  unfold high apexFees offFees
  ring

end DistinctCycleLengths.Structure.NetworkRecursion
end
