module

public import DistinctCycleLengths.Deletion
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FieldSimp

/-! The finite product law for keeping each edge with probability q.
The weights are explicit finite sums, including q = 0 and q = 1. -/
@[expose] public section

namespace DistinctCycleLengths
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {α : Type*} [DecidableEq α]

def mass (q : ℝ) (E K : Finset α) : ℝ := q ^ K.card * (1-q) ^ (E \ K).card

theorem survival_weight (q : ℝ) {E C : Finset α} (hc : C ⊆ E) :
    ∑ K ∈ E.powerset, (if C ⊆ K then mass q E K else 0) = q ^ C.card := by
  let f (e : α) : ℝ := if e ∈ C then 0 else 1 - q
  have h := Finset.prod_add (fun _ : α => q) f E
  have left : ∏ e ∈ E, (q + f e) = q ^ C.card := by
    have form (e : α) : q + f e = if e ∈ C then q else 1 := by
      by_cases he : e ∈ C <;> simp [f, he]
    simp_rw [form]
    rw [prod_ite]
    simp [filter_mem_eq_inter, inter_eq_right.mpr hc]
  rw [← left, h]
  apply sum_congr rfl
  intro K hK
  by_cases sub : C ⊆ K
  · have onDiff (e : α) (he : e ∈ E \ K) : f e = 1-q := by
      have hnot : e ∉ C := fun hC => (mem_sdiff.mp he).2 (sub hC)
      simp [f, hnot]
    simp [sub, mass, prod_congr rfl onDiff]
  · obtain ⟨e,he,hem⟩ := not_subset.mp sub
    have zero : ∏ i ∈ E \ K, f i = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨hc he,hem⟩) (by simp [f, he])
    simp [sub,zero]

theorem mass_sum (q : ℝ) (E : Finset α) : ∑ K ∈ E.powerset, mass q E K = 1 := by
  simpa using survival_weight q (empty_subset E)

theorem deletion_weight (q : ℝ) {E : Finset α} {e : α} (he : e ∈ E) :
    ∑ K ∈ E.powerset, (if e ∉ K then mass q E K else 0) = 1-q := by
  have h := survival_weight q (singleton_subset_iff.mpr he)
  simp only [singleton_subset_iff, card_singleton, pow_one] at h
  have add : (∑ K ∈ E.powerset, (if e ∉ K then mass q E K else 0)) +
      (∑ K ∈ E.powerset, (if e ∈ K then mass q E K else 0)) = 1 := by
    rw [← sum_add_distrib, ← mass_sum q E]
    apply sum_congr rfl
    intro K _
    by_cases hk : e ∈ K <;> simp [hk]
  linarith

theorem rank_expectation {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (rank G : ℝ) ≤ (edgeCount G : ℝ) * (1-q) + ∑ c ∈ cycleSets G, q ^ c.card := by
  let E := G.edgeFinset
  let W := mass q E
  let D (K : Finset (Edge n)) := ∑ e ∈ E, (if e ∉ K then W K else 0)
  let S (K : Finset (Edge n)) := ∑ c ∈ cycleSets G, (if c ⊆ K then W K else 0)
  have step (K : Finset (Edge n)) (hk : K ∈ E.powerset) :
      (rank G : ℝ) * W K ≤ D K + S K := by
    have hw : 0 ≤ W K := mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
    have det : (rank G : ℝ) ≤ ((E \ K).card : ℝ) + (((cycleSets G).filter (· ⊆ K)).card : ℝ) := by
      exact_mod_cast rank_le_deleted_add_cycles G hG K (mem_powerset.mp hk)
    have hd : D K = ((E \ K).card : ℝ) * W K := by
      simp only [D, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sdiff_eq_filter]
    have hs : S K = (((cycleSets G).filter (· ⊆ K)).card : ℝ) * W K := by
      simp [S, ← Finset.sum_filter, nsmul_eq_mul]
    rw [hd,hs, ← add_mul]
    exact mul_le_mul_of_nonneg_right det hw
  have total := Finset.sum_le_sum step
  rw [← Finset.mul_sum, mass_sum, mul_one, sum_add_distrib] at total
  have dsum : ∑ K ∈ E.powerset, D K = (edgeCount G : ℝ) * (1-q) := by
    unfold D
    rw [sum_comm]
    exact (sum_congr rfl fun e he => deletion_weight q he).trans (by simp [E,edgeCount]; ring)
  have ssum : ∑ K ∈ E.powerset, S K = ∑ c ∈ cycleSets G, q ^ c.card := by
    unfold S
    rw [sum_comm]
    exact sum_congr rfl fun c hc => survival_weight q (mem_powerset.mp (mem_filter.mp hc).1)
  rwa [dsum,ssum] at total

end
end DistinctCycleLengths
