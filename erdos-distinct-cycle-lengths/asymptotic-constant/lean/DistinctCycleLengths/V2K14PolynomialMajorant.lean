module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The quadratic upper profile of a quartic simplex density in Appendix A. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Simplex

theorem centered_quartic_bound (b₀ b₁ b₂ b₃ b₄ z h : ℝ) (inside : |z| ≤ h) :
    b₀ + b₁*z + b₂*z^2 + b₃*z^3 + b₄*z^4 ≤
      b₀ + b₁*z + b₂*z^2 + |b₃| * h^3 + max b₄ 0*h^4 := by
  have third : b₃*z^3 ≤ |b₃| * h^3 := calc
    _ ≤ |b₃*z^3| := le_abs_self _
    _ = |b₃| * |z|^3 := by rw [abs_mul, abs_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg z) inside 3) (abs_nonneg b₃)
  have fourth : b₄*z^4 ≤ max b₄ 0*h^4 := calc
    _ ≤ max b₄ 0*z^4 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = max b₄ 0 * |z|^4 := by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ z^4)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg z) inside 4) (le_max_right _ _)
  linarith

theorem quadratic_round_up (a b c A B C t : ℝ)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (ht : 0 ≤ t) :
    a + b*t + c*t^2 ≤ A + B*t + C*t^2 := by
  gcongr

end DistinctCycleLengths.V2K14.Simplex
