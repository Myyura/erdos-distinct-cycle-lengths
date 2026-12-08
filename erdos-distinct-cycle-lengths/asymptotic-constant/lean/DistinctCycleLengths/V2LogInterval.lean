module
public import DistinctCycleLengths.V2Deficit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rational outward bounds for the logarithms in the two-state generators.
Normalize into [1,2], use the atanh series with a geometric remainder,
and undo the power-of-two rescaling. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Real
open scoped Classical

def logPartial (v : ℚ) (n : ℕ) : ℚ :=
  2*∑ i ∈ range n, v^(2*i+1) / (2*i+1 : ℕ)

def unitLogLower (q : ℚ) (n : ℕ) := logPartial ((q-1)/(q+1)) n
def unitLogUpper (q : ℚ) (n : ℕ) :=
  let v := (q-1)/(q+1)
  logPartial v n + 2*v^(2*n+1)/(1-v^2)

theorem unitLog_bounds (q : ℚ) (hq : 1 ≤ q) (n : ℕ) :
    (unitLogLower q n : ℝ) ≤ log q ∧ log q ≤ (unitLogUpper q n : ℝ) := by
  let v := ((q:ℝ)-1)/(q+1)
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  have den : 0 < (q:ℝ)+1 := by linarith
  have vp : 0 ≤ v := div_nonneg (sub_nonneg.mpr h) den.le
  have vs : v < 1 := (div_lt_one den).mpr (by linarith)
  have eq : (1+v)/(1-v) = q := by
    apply (div_eq_iff (by linarith : 1-v ≠ 0)).mpr
    dsimp [v]
    field_simp
    ring
  have lo := sum_range_le_log_div vp vs n
  have hi := log_div_le_sum_range_add vp vs n
  rw [eq] at lo hi
  unfold unitLogLower unitLogUpper logPartial
  push_cast
  change 2* (∑ i ∈ range n, v^(2*i+1) / (2*(i:ℝ)+1)) ≤ log q ∧
    log q ≤ 2*(∑ i ∈ range n, v^(2*i+1) / (2*(i:ℝ)+1)) + 2*v^(2*n+1)/(1-v^2)
  rw [mul_div_assoc]
  constructor <;> linarith

def logLower (q : ℚ) (shift terms : ℕ) :=
  unitLogLower (2^shift*q) terms - shift*unitLogUpper 2 terms
def logUpper (q : ℚ) (shift terms : ℕ) :=
  unitLogUpper (2^shift*q) terms - shift*unitLogLower 2 terms

theorem log_bounds {q : ℚ} (hq : 0 < q) {shift : ℕ} (hs : 1 ≤ 2^shift*q) (n : ℕ) :
    (logLower q shift n : ℝ) ≤ log q ∧ log q ≤ (logUpper q shift n : ℝ) := by
  have b := unitLog_bounds _ hs n
  have b₂ := unitLog_bounds 2 (by norm_num) n
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have hlog : log (↑((2:ℚ)^shift*q) : ℝ) = (shift:ℝ)*log 2+log q := by
    push_cast; rw [log_mul (by positivity) qpos.ne', log_pow]
  rw [hlog] at b
  norm_num only [Rat.cast_ofNat] at b₂
  unfold logLower logUpper
  push_cast
  exact ⟨by linarith only [b.1,mul_le_mul_of_nonneg_left b₂.2 (Nat.cast_nonneg (α := ℝ) shift)],
    by linarith only [b.2,mul_le_mul_of_nonneg_left b₂.1 (Nat.cast_nonneg (α := ℝ) shift)]⟩

end DistinctCycleLengths.V2.TwoState
