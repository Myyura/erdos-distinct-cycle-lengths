module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Selecting a colour class in Lemma 2.1. The costs of individual
subdivisions may be unbounded. Only their total over all classes is used. -/
public section
namespace DistinctCycleLengths
open Finset
open scoped Classical

/-- If the mean deficit is at most εδ, at most an ε fraction of the
classes have deficit above δ. Among the other classes some class costs
at most the mean cost divided by (1−ε). -/
theorem choose_packing_class {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (deficit cost : ι → ℝ) (hd : ∀ i ∈ S, 0 ≤ deficit i) (hc : ∀ i ∈ S, 0 ≤ cost i)
    {ε δ M : ℝ} (hε : ε < 1) (hδ : 0 < δ) (hM : 0 ≤ M)
    (dsum : ∑ i ∈ S, deficit i ≤ ε * δ * S.card)
    (csum : ∑ i ∈ S, cost i ≤ M * S.card) :
    ∃ i ∈ S, deficit i ≤ δ ∧ cost i ≤ M / (1-ε) := by
  let bad := S.filter (fun i => δ < deficit i)
  let good := S \ bad
  have bsub : bad ⊆ S := filter_subset _ _
  have ble : (bad.card:ℝ) * δ ≤ ∑ i ∈ S, deficit i := by
    calc
      _ = ∑ _i ∈ bad, δ := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, deficit i := sum_le_sum (fun _ hi => (mem_filter.mp hi).2.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg bsub (fun i hi _ => hd i hi)
  have badN : (bad.card:ℝ) ≤ ε * S.card := by
    apply le_of_mul_le_mul_right _ hδ
    linarith [mul_right_comm ε δ (S.card:ℝ)]
  have split : (good.card:ℝ) + bad.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card bsub
  have goodN : (1-ε) * S.card ≤ (good.card:ℝ) := by linarith
  have pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr hS.card_pos
  have posG : 0 < (good.card:ℝ) := lt_of_lt_of_le (mul_pos (sub_pos.mpr hε) pos) goodN
  have hn : good.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp posG)
  by_contra! none
  have avg : (good.card:ℝ) * (M/(1-ε)) < ∑ i ∈ good, cost i := by
    calc
      _ = ∑ _i ∈ good, M/(1-ε) := by simp [nsmul_eq_mul]
      _ < _ := sum_lt_sum_of_nonempty hn fun i hi => by
        obtain ⟨hs,hb⟩ := mem_sdiff.mp hi
        exact none i hs (le_of_not_gt (fun h => hb (mem_filter.mpr ⟨hs,h⟩)))
  have all := sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := bad) (s := S))
    (f := cost) (fun i hi _ => hc i hi)
  have cpos : 0 ≤ M/(1-ε) := div_nonneg hM (sub_pos.mpr hε).le
  have low := mul_le_mul_of_nonneg_right goodN cpos
  have eq : (1-ε)*(S.card:ℝ)*(M/(1-ε)) = M*S.card := by field_simp [ne_of_gt (sub_pos.mpr hε)]
  rw [eq] at low
  exact (not_lt_of_ge (all.trans csum)) (low.trans_lt avg)

end DistinctCycleLengths
