module
public import DistinctCycleLengths.RateConstraintCount
public import DistinctCycleLengths.RateBudget
public import Mathlib.Data.Fintype.Sigma

/-! Exponential tilting of the intersection estimate. A cell records the
number of independent length constraints and the number of budget hits. -/
@[expose] public section
namespace DistinctCycleLengths.RateOverlap
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] {D : ℕ}

theorem exponential_sum (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (row col : E → Fin (D+1)) (ell : E → ℕ) (c m a b α : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 ≤ α) (small : α ≤ 1)
    (tilt_a : Real.exp m*a ≤ α) (tilt_b : Real.exp m*b ≤ α)
    (constraint : ∀ e, c*ell e ≤ m*((row e).val+(col e).val))
    (multiple : ∀ e, 2 ≤ ell e → 2 ≤ (row e).val+(col e).val)
    (cell : ∀ i j : Fin (D+1), (∑ e, if row e=i ∧ col e=j then w e else 0) ≤ a^i.val*b^j.val) :
    (∑ e, if 2 ≤ ell e then w e*Real.exp (c*ell e) else 0) ≤ ((D:ℝ)+1)^2*α^2 := by
  let f e := if 2 ≤ ell e then w e*Real.exp (c*ell e) else 0
  have split : (∑ e, f e) = ∑ i, ∑ j, ∑ e, if row e=i ∧ col e=j then f e else 0 := by
    rw [sum_comm]
    conv_rhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl; intro e _
    simp [ite_and]
  have bound (i j : Fin (D+1)) : (∑ e, if row e=i ∧ col e=j then f e else 0) ≤ α^2 := by
    by_cases ij : 2 ≤ i.val+j.val
    · have B : (∑ e, if row e=i ∧ col e=j then f e else 0) ≤
          Real.exp (m*(i.val+j.val))*(∑ e, if row e=i ∧ col e=j then w e else 0) := by
        rw [mul_sum]; apply sum_le_sum; intro e _
        by_cases hit : row e=i ∧ col e=j
        · simp only [ite_eq_left hit,f]
          by_cases multi : 2 ≤ ell e
          · rw [ite_eq_left multi,mul_comm]
            apply mul_le_mul_of_nonneg_right _ (hw e); apply Real.exp_le_exp.mpr
            simpa [hit.1,hit.2] using constraint e
          · rw [ite_eq_right multi]; exact mul_nonneg (Real.exp_nonneg _) (hw e)
        · simp [hit]
      apply B.trans
      calc
        _ ≤ Real.exp (m*(i.val+j.val))*(a^i.val*b^j.val) := mul_le_mul_of_nonneg_left (cell i j) (Real.exp_nonneg _)
        _ = (Real.exp m*a)^i.val * (Real.exp m*b)^j.val := by
          rw [mul_add,Real.exp_add,mul_comm m (i.val:ℝ),mul_comm m (j.val:ℝ),Real.exp_nat_mul, Real.exp_nat_mul,mul_pow,mul_pow]; ring
        _ ≤ α^i.val*α^j.val := mul_le_mul (pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) ha) tilt_a _)
            (pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hb) tilt_b _) (by positivity) (by positivity)
        _ ≤ α^2 := by rw [← pow_add]; exact pow_le_pow_of_le_one hα small ij
    · have zero (e) : (if row e=i ∧ col e=j then f e else 0) = 0 := by
        by_cases hit : row e=i ∧ col e=j
        · have ne : ¬2 ≤ ell e := fun he => ij (by simpa [hit.1,hit.2] using multiple e he)
          simp [hit,f,ne]
        · simp [hit]
      simp [zero,sq_nonneg]
  change (∑ e, f e) ≤ _
  rw [split]
  calc
    _ ≤ ∑ _i : Fin (D+1), ∑ _j : Fin (D+1), α^2 := sum_le_sum (fun i _ => sum_le_sum (fun j _ => bound i j))
    _ = _ := by simp; ring

/-- A disjoint geometric/budget product. The number of requested budget
labels may depend on the entire sampled subdivision. -/
theorem joint_cells {X : Type*} [Fintype X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (p : (x : X) → Y x → ℝ)
    (row : X → Fin (D+1)) (col : (x : X) → Y x → Fin (D+1)) (a b : ℝ) (hb : 0 ≤ b)
    (geo : ∀ i : Fin (D+1), (∑ x, if row x=i then w x else 0) ≤ a^i.val)
    (budget : ∀ x (j : Fin (D+1)), (∑ y, if col x y=j then p x y else 0) ≤ b^j.val)
    (i j : Fin (D+1)) :
    (∑ e : Sigma Y, if row e.1=i ∧ col e.1 e.2=j then w e.1*p e.1 e.2 else 0) ≤
      a^i.val*b^j.val := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ x, (if row x=i then w x else 0)*b^j.val := by
      apply sum_le_sum; intro x _
      by_cases hit : row x=i
      · simp only [hit,true_and,ite_true]
        apply le_trans _ (mul_le_mul_of_nonneg_left (budget x j) (hw x))
        rw [mul_sum]; apply le_of_eq; apply sum_congr rfl; intro y _; split_ifs <;> simp
      · simp [hit]
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (geo i) (pow_nonneg hb _)

end
end DistinctCycleLengths.RateOverlap
