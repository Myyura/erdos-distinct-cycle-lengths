module
public import DistinctCycleLengths.CurrentPaper

/-! The inequalities for the simple-graph extremal function in the introduction.
Their coefficient bounds are the two numerical inputs from Section 7. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentPaper
open Filter

/-- A strict lower bound on the sharp coefficient applies at every sufficiently
large order. A strict upper bound applies at every positive order. -/
theorem prescribed_order_of_coefficient_bounds {a b : ℝ}
    (lower : a < sharpCoefficient) (upper : sharpCoefficient < b) :
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + a * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + b * Real.sqrt n) := by
  constructor
  · filter_upwards [theorem_1_1.1.eventually_const_lt lower, eventually_ge_atTop 1] with n h hn
    have pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have h' := (lt_div_iff₀ (Real.sqrt_pos.2 pos)).1 (show a < ((extremalEdges n : ℝ) - n) / Real.sqrt n from h)
    linarith only [h']
  · intro n hn
    obtain ⟨explicit, strict⟩ := theorem_1_2.2 n hn
    exact (explicit.trans_lt strict).trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_right upper.le (Real.sqrt_nonneg _)) _)

theorem numerical_prescribed_order
    (lower : 1.575237708669818346654938 < sharpCoefficient)
    (upper : sharpCoefficient < 1.57659245849) :
    (∀ᶠ n : ℕ in atTop, (n : ℝ) + 1.5752 * Real.sqrt n < extremalEdges n) ∧
    (∀ n : ℕ, 1 ≤ n → (extremalEdges n : ℝ) < n + 1.5766 * Real.sqrt n) :=
  prescribed_order_of_coefficient_bounds
    (lt_trans (by norm_num) lower) (lt_trans upper (by norm_num))

end DistinctCycleLengths.CurrentPaper
