module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Section 3, endpoint evaluation for the profit of added loops. -/

@[expose] public section

namespace DistinctCycleLengths.Mesh

open Filter
open scoped Topology BigOperators
noncomputable section

/-- Primitive normalized to vanish at infinity of the profit density
`(2 - t) exp(-at)` of the added loops. -/
def loopPrimitive (a t : ℝ) : ℝ := (t / a + (1 / a ^ 2 - 2 / a)) * Real.exp (-a * t)

theorem loopPrimitive_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (loopPrimitive a) ((2 - t) * Real.exp (-a * t)) t := by
  have h := (((hasDerivAt_id' t).div_const a).add_const (1 / a ^ 2 - 2 / a)).mul
    ((hasDerivAt_const_mul (-a) (x := t)).exp)
  convert h using 1
  · rfl
  · field_simp
    ring

theorem loopPrimitive_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (loopPrimitive a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * Real.exp (-a * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  have h0 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have h := (h1.div_const a).add (h0.const_mul (1 / a ^ 2 - 2 / a))
  simp only [zero_div, mul_zero, add_zero] at h
  exact h.congr (fun t => by dsimp [loopPrimitive]; ring)

theorem loop_profit_endpoints {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t => loopPrimitive (4 * k) t - loopPrimitive (4 * k) 0) atTop
      (𝓝 (1 / (2 * k) - 1 / (16 * k ^ 2))) := by
  have h := (loopPrimitive_limit (show 0 < 4 * k by positivity)).sub_const (loopPrimitive (4*k) 0)
  convert h using 2
  simp [loopPrimitive]
  ring

end
end DistinctCycleLengths.Mesh
