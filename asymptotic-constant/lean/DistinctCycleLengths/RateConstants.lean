module
public import DistinctCycleLengths.RateMatching

/-! Explicit step, repair, and codegree tolerances for growing rank.
One unit of continuous time consists of N rounds of size 1/N. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound.Process
open Finset
open scoped Classical
noncomputable section
variable {E V J : Type*} [Fintype E] [DecidableEq V]
variable (P : Process E V J)

theorem exp_affine {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) : Real.exp x ≤ 1+2*x := by
  apply (Real.exp_le_two_add_div_two_sub hx (by linarith)).trans
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith [mul_nonneg hx (show 0 ≤ 1-x by linarith)]

theorem constants_of_bounds {D : ℝ} (H : P.Valid D) (hD : 1 ≤ D) (hη : 0 < P.η) (hη1 : P.η ≤ 1)
    (step : P.h*D ≤ 1/8) (small : D^2*P.u ≤ 1/40) (variance : 16*D^3*P.u ≤ P.η^3) :
    P.Constants D P.η := by
  have h0 := H.positiveStep
  have u0 := H.pairTolerance.le
  have D0 : 0 ≤ D := by linarith
  have h1 : P.h ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hD h0]
  have m0 : 0 ≤ 9*D^2*P.u/2 := by positivity
  have m1 : P.h*(9*D^2*P.u/2) ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right h1 m0]
  have exp1 := exp_affine (mul_nonneg h0 m0) m1
  have w0 : 0 ≤ P.h*(2*D+9*D^2*P.u/2) := by positivity
  have w1 : P.h*(2*D+9*D^2*P.u/2) ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right h1 m0]
  have exp2 := exp_affine w0 w1
  refine ⟨D0,hη,hη1,9*D^2*P.u,2,by positivity,by norm_num,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right h1 m0]
  · linarith
  · apply (div_le_iff₀ (sq_pos_of_pos hη)).mpr
    have cmp := mul_le_mul_of_nonneg_right hD (show 0 ≤ D^2*P.u by positivity)
    nlinarith only [variance,cmp,show 0 ≤ D^3*P.u by positivity]

theorem polynomial_constants {D k : ℝ} (H : P.Valid D) (hk : 2 ≤ k) (hD : 1 ≤ D) (rank : D ≤ k^6)
    (step : P.h = (k^10)⁻¹) (eta : P.η = (k^16)⁻¹) (pair : P.u = (k^72)⁻¹) : P.Constants D P.η := by
  have k0 : 0 < k := by linarith
  have k1 : 1 ≤ k := by linarith
  have D0 : 0 ≤ D := by linarith
  have k8 : 8 ≤ k^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hk 4]
  have k40 : 40 ≤ k^60 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hk 60); norm_num
  have k16 : 16 ≤ k^6 := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hk 6); norm_num
  apply P.constants_of_bounds H hD
  · rw [eta]; positivity
  · rw [eta]; simpa only [inv_le_one₀ (pow_pos k0 _)] using one_le_pow₀ k1 (n := 16)
  · rw [step,← div_eq_inv_mul]; apply (div_le_iff₀ (pow_pos k0 _)).mpr
    have eq : k^10 = k^6*k^4 := by ring
    nlinarith only [rank,mul_le_mul_of_nonneg_left k8 (pow_nonneg k0.le 6),eq]
  · rw [pair,← div_eq_mul_inv]; apply (div_le_iff₀ (pow_pos k0 _)).mpr
    have eq : k^72 = (k^6)^2 * k^60 := by ring
    nlinarith only [pow_le_pow_left₀ D0 rank 2,mul_le_mul_of_nonneg_left k40 (sq_nonneg (k^6)),eq]
  · rw [eta,pair,inv_pow,← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ (pow_pos k0 _) (pow_pos (pow_pos k0 _) _)).mpr
    have eq : k^72 = k^6 * (k^6)^3 * (k^16)^3 := by ring
    have h := mul_le_mul_of_nonneg_right k16 (show 0 ≤ (k^6)^3 by positivity)
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0 rank 3) (by norm_num : (0:ℝ) ≤ 16)
    nlinarith only [eq,mul_le_mul_of_nonneg_right (show 16*D^3 ≤ k^6*(k^6)^3 by linarith only [h,hh])
      (show 0 ≤ (k^16)^3 by positivity)]

end
end DistinctCycleLengths.RateRound.Process
