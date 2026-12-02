module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Finite time grid for Lemma 3.2. The active rank estimate with coefficient
3 leaves enough room for a left endpoint sum with k² steps. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset
open scoped BigOperators

theorem reciprocal_log_step {j : ℕ} (hj : 3 ≤ j) :
    3/(j:ℝ) ≤ 4*(Real.log (j+1) - Real.log j) := by
  have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have sp : 0 < (j:ℝ)+1 := by positivity
  have l := Real.log_le_sub_one_of_pos (div_pos jp sp)
  rw [Real.log_div jp.ne' sp.ne'] at l
  have h₁ : 3/(j:ℝ) ≤ 4/(j+1:ℝ) := by
    have h : (3:ℝ) ≤ j := by exact_mod_cast hj
    field_simp; linarith
  have h₂ : 1/((j:ℝ)+1) = 1 - j/(j+1:ℝ) := by field_simp; ring
  have eq : 4/(j+1:ℝ) = 4*(1/(j+1:ℝ)) := by ring
  linarith

theorem time_budget {k : ℕ} (hk : 4 ≤ k) (J A : ℕ → ℝ) (γ : ℝ)
    (start : γ ≤ J 0) (step : ∀ t < k^2, J t - 2/(k:ℝ)^2*A t ≤ J (t+1))
    (early : ∀ t < k, A t ≤ γ)
    (late : ∀ t, k ≤ t → t < k^2 → A t ≤ 3*(k:ℝ)/t) :
    γ - (2*γ+8*Real.log k)/(k:ℝ) ≤ J (k^2) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ks : k ≤ k^2 := by nlinarith
  have early_sum (t : ℕ) (ht : t ≤ k) : γ - (t:ℝ)*(2/(k:ℝ)^2)*γ ≤ J t := by
    induction t with
    | zero => simpa using start
    | succ t ih =>
      have h := ih (by omega)
      have f := step t (by omega)
      have cost := mul_le_mul_of_nonneg_left (early t (by omega)) (by positivity : 0 ≤ 2/(k:ℝ)^2)
      push_cast; linarith
  have first : γ-2*γ/(k:ℝ) ≤ J k := by
    convert early_sum k le_rfl using 1
    field_simp
  have late_sum (s : ℕ) (endp : k+s ≤ k^2) :
      γ - 2*γ/(k:ℝ) - 8/(k:ℝ)*(Real.log (k+s:ℕ)-Real.log k) ≤ J (k+s) := by
    induction s with
    | zero => simpa using first
    | succ s ih =>
      let t := k+s
      have hh := ih (by omega)
      have h := step t (by dsimp [t]; omega)
      have l := late t (by dsimp [t]; omega) (by dsimp [t]; omega)
      have tpos : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by dsimp [t]; omega)
      have harmonic := reciprocal_log_step (j := t) (by dsimp [t]; omega)
      have cost := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/(k:ℝ)^2)
      have c : 2/(k:ℝ)^2*(3*k/t) = (2/(k:ℝ))*(3/t) := by field_simp
      rw [c] at cost
      have cmp := mul_le_mul_of_nonneg_left harmonic (by positivity : 0 ≤ 2/(k:ℝ))
      change γ-2*γ/k-8/k*(Real.log (t:ℝ)-Real.log k) ≤ J t at hh
      change γ-2*γ/k-8/k*(Real.log (↑(t+1):ℝ)-Real.log k) ≤ J (t+1)
      push_cast
      have loggain : 2/(k:ℝ)^2*A t ≤ 8/k * (Real.log (t+1:ℝ)-Real.log t) := by
        calc
          _ ≤ 2/(k:ℝ)*(3/t) := cost
          _ ≤ _ := cmp.trans_eq (by ring)
      linarith only [h,hh,loggain]
  have last := late_sum (k^2-k) (by omega)
  rw [Nat.add_sub_of_le ks,Nat.cast_pow,Real.log_pow] at last
  convert last using 1
  ring

end DistinctCycleLengths.Mesh.Cutoff
