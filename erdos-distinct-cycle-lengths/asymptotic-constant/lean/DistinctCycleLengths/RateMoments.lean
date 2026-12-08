module
public import DistinctCycleLengths.RateRound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Field

/-! Conditional candidate weights in a nibble round. The current list
changes the survival law; weights of a different, unexpired list can
be updated with the same marks. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound
open Finset HadwigerLean.FiniteBernoulli
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

def conditional (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V)
    (X : ((E ⊕ V) → Bool) → ℝ) :=
  (∑ ω, if ω ∈ survived edge S then weight (expMarkProbability (rate edge w h)) ω * X ω else 0) /
    probRound edge w h (survived edge S)

def candidate (edge : E → Finset V) (h : ℝ) (T : Finset V) (a : ℝ) (ω : (E ⊕ V) → Bool) : ℝ :=
  if ω ∈ survived edge T then Real.exp (h*((T.card:ℝ)-1))*a else 0

theorem conditional_survival (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S T : Finset V) (a : ℝ) :
    conditional edge w h S (fun ω => if ω ∈ survived edge T then a else 0) =
      Real.exp (h*((S.card:ℝ)-(S∪T).card+kappa edge w (S∪T)-kappa edge w S))*a := by
  have hh : conditional edge w h S (fun ω => if ω ∈ survived edge T then a else 0) =
      (probRound edge w h (survived edge (S∪T)) * a) / probRound edge w h (survived edge S) := by
    unfold conditional
    congr 1
    unfold probRound prob
    rw [survived_union,sum_mul]
    apply sum_congr rfl; intro ω _
    by_cases hs : ω ∈ survived edge S <;> by_cases ht : ω ∈ survived edge T <;> simp [hs,ht]
  rw [hh,survival,survival, mul_div_right_comm, ← Real.exp_sub]
  congr 2; ring

theorem conditional_candidate (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S T : Finset V) (a : ℝ) :
    conditional edge w h S (candidate edge h T a) =
      Real.exp (h*(((S∩T).card:ℝ)-1+kappa edge w (S∪T)-kappa edge w S))*a := by
  unfold candidate
  rw [conditional_survival,← mul_assoc,← Real.exp_add]
  have hc : ((S∪T).card:ℝ)+((S∩T).card:ℝ) = (S.card:ℝ)+T.card := by
    exact_mod_cast card_union_add_card_inter S T
  congr 2
  linear_combination -h*hc

theorem conditional_candidate_ge (edge : E → Finset V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (h : ℝ) (hh : 0 ≤ h) (S T : Finset V) (hit : (S∩T).Nonempty) (a : ℝ) (ha : 0 ≤ a) :
    a ≤ conditional edge w h S (candidate edge h T a) := by
  rw [conditional_candidate]
  apply le_mul_of_one_le_left ha
  apply Real.one_le_exp_iff.mpr
  apply mul_nonneg hh
  have hk := kappa_mono edge w hw (subset_union_left (s₂ := T) (s₁ := S))
  have hc : (1:ℝ) ≤ (S∩T).card := by exact_mod_cast card_pos.mpr hit
  linarith

theorem conditional_product (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S T U : Finset V) (a b : ℝ) :
    conditional edge w h S (fun ω => candidate edge h T a ω * candidate edge h U b ω) =
      Real.exp (h*((T.card:ℝ)+U.card-2+S.card-(S∪(T∪U)).card+
        kappa edge w (S∪(T∪U))-kappa edge w S))*(a*b) := by
  have hh : (fun ω => candidate edge h T a ω * candidate edge h U b ω) =
      (fun ω => if ω ∈ survived edge (T∪U) then
        (Real.exp (h*((T.card:ℝ)-1))*a)*(Real.exp (h*((U.card:ℝ)-1))*b) else 0) := by
    funext ω; rw [survived_union]
    by_cases ht : ω ∈ survived edge T <;> by_cases hu : ω ∈ survived edge U <;> simp [candidate,ht,hu]
  rw [hh,conditional_survival]
  calc
    _ = (Real.exp (h*((S.card:ℝ)-(S∪(T∪U)).card+kappa edge w (S∪(T∪U))-kappa edge w S))*
        Real.exp (h*((T.card:ℝ)-1))*Real.exp (h*((U.card:ℝ)-1))) * (a*b) := by ring
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 2; ring

theorem conditional_sum {I : Type*} (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V)
    (t : Finset I) (X : I → ((E ⊕ V) → Bool) → ℝ) :
    conditional edge w h S (fun ω => ∑ i ∈ t, X i ω) = ∑ i ∈ t, conditional edge w h S (X i) := by
  unfold conditional; rw [← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl; intro ω _
  by_cases hs : ω ∈ survived edge S <;> simp [hs,mul_sum]

theorem conditional_mono (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V)
    (hh : 0 ≤ h) (hw : ∀ e, 0 ≤ w e) (cap : ∀ v, load edge w v ≤ 1)
    {X Y : ((E ⊕ V) → Bool) → ℝ} (le : ∀ ω, X ω ≤ Y ω) :
    conditional edge w h S X ≤ conditional edge w h S Y := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (survival_positive edge w h S).le
  apply sum_le_sum; intro ω _
  by_cases hs : ω ∈ survived edge S
  · simp only [ite_eq_left hs]
    exact mul_le_mul_of_nonneg_left (le ω) (weight_nonneg _ (probabilities_valid edge w h hh hw cap) ω)
  · simp [hs]

theorem conditional_const (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V) (c : ℝ) :
    conditional edge w h S (fun _ => c) = c := by
  have hc := conditional_survival edge w h S (∅ : Finset V) c
  have he : survived edge (∅ : Finset V) = Set.univ := by ext; simp [survived,marks]
  simpa [he] using hc

theorem conditional_affine (edge : E → Finset V) (w : E → ℝ) (h : ℝ) (S : Finset V)
    (X Y : ((E ⊕ V) → Bool) → ℝ) (a b : ℝ) :
    conditional edge w h S (fun ω => X ω + a*Y ω+b) =
    conditional edge w h S X + a*conditional edge w h S Y+b := by
  nth_rw 2 [← conditional_const edge w h S b]
  unfold conditional
  rw [mul_div_assoc',← add_div,← add_div]
  congr 1; rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro ω _
  by_cases hs : ω ∈ survived edge S <;> simp [hs]; ring

end
end DistinctCycleLengths.RateRound
