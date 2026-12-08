module
public import DistinctCycleLengths.RateConstants
public import Mathlib.Algebra.Field.GeomSum

/-! A polynomial round schedule with a uniform error in the geometric
stage weights for the prescribed-order matching. -/
@[expose] public section
namespace DistinctCycleLengths.RateRound.Process
open Finset
open scoped Classical
noncomputable section
variable {E V J : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
variable (P : Process E V J)

private theorem powers {k : ℝ} (hk : 2 ≤ k) {a b : ℕ} (hab : a ≤ b) : k^a ≤ k^b :=
  pow_le_pow_right₀ (by linarith) hab

theorem polynomial_matching {D k : ℝ} (H : P.Valid D) (hk : 2 ≤ k) (hD : 1 ≤ D) (rank : D ≤ k^6)
    (step : P.h = (k^10)⁻¹) (eta : P.η = (k^16)⁻¹) (pair : P.u = (k^72)⁻¹)
    (T : ℕ) (time : (T:ℝ) ≤ k^11)
    (overlap : ∀ i < T, ∃ c : ℝ, P.h*i ≤ c ∧ P.Overlap (P.stage i) c ((k^90)⁻¹))
    (score : E → ℝ) (hs : ∀ e, 0 ≤ score e) :
    ∃ M : Finset E, (M : Set E).Pairwise (fun e f => Disjoint (P.edge e) (P.edge f)) ∧
      (1-2/k^2)*(∑ i ∈ range T, P.h*Real.exp (-P.h)^i*(∑ e, score e*P.initial (P.stage i) e)) ≤
      ∑ e ∈ M, score e := by
  have k0 : 0 < k := by linarith
  have D0 : 0 ≤ D := by linarith
  have u0 := H.pairTolerance.le
  have h0 := H.positiveStep
  have k2 : 2 ≤ k^3 := by exact hk.trans (by simpa using (powers hk (show 1 ≤ 3 by omega)))
  have k4 : 4 ≤ k^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hk 3]
  have k59 : 4 ≤ k^59 := k4.trans (powers hk (by omega))
  have growth : Real.exp ((P.h*T)*(2*D^2*P.u)) ≤ 2 := by
    have bound : (P.h*T)*(2*D^2*P.u) ≤ 1/2 := by
      rw [step,pair]
      have cmp := mul_le_mul time (pow_le_pow_left₀ D0 rank 2) (sq_nonneg D) (pow_nonneg k0.le 11)
      field_simp
      nlinarith only [cmp,mul_le_mul_of_nonneg_left k59 (show 0 ≤ k^23 by positivity)]
    have nonneg : 0 ≤ (P.h*T)*(2*D^2*P.u) := by positivity
    linarith only [exp_affine nonneg bound,bound]
  obtain ⟨M,hm,bound⟩ := P.multistage_matching H (P.polynomial_constants H hk hD rank step eta pair)
    H.repairTolerance T 2 ((k^90)⁻¹) (by positivity) growth overlap score hs
  refine ⟨M,hm,le_trans ?_ bound⟩
  rw [mul_sum]
  apply sum_le_sum; intro i hi
  have it : (i:ℝ) ≤ (T:ℝ) := by exact_mod_cast (mem_range.mp hi).le
  have score0 := sum_nonneg (s := univ) (fun e _ => mul_nonneg (hs e) (H.initial_nonneg (P.stage i) e))
  have a : P.h*D ≤ 1/k^2 := by
    rw [step,← div_eq_inv_mul]
    apply (div_le_div_iff₀ (pow_pos k0 10) (pow_pos k0 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right rank (sq_nonneg k),powers hk (show 8 ≤ 10 by omega)]
  have ex : 1-1/k^2 ≤ Real.exp (-P.h*D) := by linarith only [Real.add_one_le_exp (-P.h*D),a]
  have extra : (i:ℝ)*(P.η+P.η+2*(k^90)⁻¹/P.u) ≤ 1/k^2 := by
    rw [eta,pair,div_inv_eq_mul]
    have iBound := it.trans time
    apply (mul_le_mul_of_nonneg_right iBound (show 0 ≤ _+_+_ by positivity)).trans
    field_simp
    have le := mul_le_mul_of_nonneg_left k4 (show 0 ≤ k^2 by positivity)
    have slack := powers hk (show 0 ≤ 2 by omega)
    nlinarith only [le,slack]
  have loss0 : 0 ≤ 1-1/k^2 := by
    have ksq := powers hk (show 0 ≤ 2 by omega)
    rw [sub_nonneg,div_le_one (sq_pos_of_pos k0)]; simpa using ksq
  have hh := mul_le_mul ex (sub_le_sub_left extra 1) loss0 (Real.exp_nonneg _)
  have low : 1-2/k^2 ≤ Real.exp (-P.h*D)*(1-(i:ℝ)*(P.η+P.η+2*(k^90)⁻¹/P.u)) := by
    nlinarith only [hh,sq_nonneg ((k^2)⁻¹),one_div (k^2),div_eq_mul_inv 2 (k^2)]
  have factor := mul_nonneg (mul_nonneg h0 (pow_nonneg (Real.exp_nonneg (-P.h)) i)) score0
  convert mul_le_mul_of_nonneg_right low factor using 1; ring

end
end DistinctCycleLengths.RateRound.Process
