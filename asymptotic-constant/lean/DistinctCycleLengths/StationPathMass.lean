module
public import DistinctCycleLengths.StationProjections
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit bounds on the number of available station paths in a family
of cycles of small binary rank (the ordinary groups in Lemma 4.9). -/
@[expose] public section
namespace DistinctCycleLengths.Stations
open Finset Mesh.EarCount
open scoped Classical

theorem projected_path_mass {J : Type*} [Fintype J] (p d : J → ℕ) {k : ℕ} {ε B r : ℝ}
    (hk : 1 < (k:ℝ)) (ep : 0≤ε) (dims : (∑ j,(d j:ℝ)) ≤ 2*r)
    (rank : r ≤ B*Real.log k) (paths : ∀ j, (p j : ℝ) ≤ ε*k)
    (span : ∀ j, p j+1 ≤ 2^(d j)) :
    (∑ j, (p j:ℝ)) ≤ 4*B*Real.log 2*ε*k+2*r*Real.sqrt k := by
  let t := Real.log k/(2*Real.log 2)
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have kp : 0<(k:ℝ) := zero_lt_one.trans hk
  have lp := Real.log_pos hk
  have tp : 0<t := div_pos lp (by positivity)
  have mass (j) : (p j:ℝ) ≤ (d j:ℝ)*(ε*k/t + Real.sqrt k) := by
    by_cases high : t≤d j
    · have h := mul_le_mul_of_nonneg_right high (show 0≤ε*k/t by positivity)
      have ht : t*(ε*k/t) = ε*k := by field_simp
      rw [ht] at h
      nlinarith only [paths j,h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (d j)) (Real.sqrt_nonneg (k:ℝ))]
    · have low := lt_of_not_ge high
      by_cases zero : d j=0
      · have := span j
        rw [zero,pow_zero] at this
        simp [show p j=0 by omega,zero]
      · have d1 : (1:ℝ)≤d j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
        have b : (2:ℝ)^(d j) ≤ Real.sqrt k := by
          have low' := (lt_div_iff₀ (by positivity : (0:ℝ)<2*Real.log 2)).mp low
          apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr kp)).mp
          rw [Real.log_pow,Real.log_sqrt kp.le]
          linarith only [low']
        have ct : (p j:ℝ) ≤ (2:ℝ)^(d j) := by exact_mod_cast (Nat.le_of_succ_le (span j))
        nlinarith only [ct,b,mul_le_mul_of_nonneg_right d1 (Real.sqrt_nonneg (k:ℝ)),
          mul_nonneg (Nat.cast_nonneg (α:=ℝ) (d j)) (show 0≤ε*k/t by positivity)]
  have total := sum_le_sum (s:=univ) (fun i _ => mass i)
  rw [← sum_mul] at total
  have first := mul_le_mul_of_nonneg_right dims (show 0≤ε*k/t+Real.sqrt k by positivity)
  have second := mul_le_mul_of_nonneg_right rank (show 0≤2*(ε*k/t) by positivity)
  have eq : B*Real.log k*(2*(ε*k/t)) = 4*B*Real.log 2*ε*k := by dsimp [t]; field_simp; ring
  rw [eq] at second
  nlinarith only [total,first,second]

end DistinctCycleLengths.Stations
