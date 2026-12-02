module

public import DistinctCycleLengths.ExhaustionFamily

/-! Choosing the second cutoff and the rank decrement. All choices are
made after fixing the matching threshold δ; the global profit allowance
remains independent of δ. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion
open Filter
open scoped Classical Topology
noncomputable section

theorem second_scale {C δ : ℝ} (cp : 0<C) (dp : 0<δ) :
    ∃ γ a : ℝ, 0<γ ∧ 0<a ∧ ∀ᶠ k : ℕ in atTop, ∃ K : ℕ,2≤K ∧ K≤k ∧
      (K:ℝ)^2 ≤ δ*(k:ℝ)^2 ∧ ∀ u : ℝ,0≤u → u≤2*γ+4*a^2/δ → C*u^((1:ℝ)/4)/K ≤ 1/(k:ℝ) := by
  let p := min (Real.sqrt δ) 1
  have pp : 0<p := lt_min (Real.sqrt_pos.mpr dp) zero_lt_one
  have p1 : p≤1 := min_le_right ..
  have sq : p^2≤δ := (pow_le_pow_left₀ pp.le (min_le_left ..) 2).trans_eq (Real.sq_sqrt dp.le)
  let s := p/(2*C)
  have sp : 0<s := div_pos pp (by positivity)
  let γ := s^4/4
  let a := Real.sqrt (δ*s^4/8)
  have ga : 2*γ+4*a^2/δ = s^4 := by
    dsimp [γ,a]; rw [Real.sq_sqrt (by positivity)]; field_simp; ring
  refine ⟨γ,a,by dsimp [γ]; positivity,by dsimp [a]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil (4/p))] with k hk
  have kp : 4≤p*(k:ℝ) := by
    have le : 4/p ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    exact (div_le_iff₀ pp).mp le |>.trans_eq (mul_comm ..)
  let K := ⌊p*(k:ℝ)⌋₊
  have lo : (K:ℝ)≤p*k := Nat.floor_le (by positivity)
  have hi : p*k < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have kl : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  have kk : K ≤ k := by exact_mod_cast (lo.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) p1))
  have small : (K:ℝ)^2 ≤ δ*(k:ℝ)^2 := (pow_le_pow_left₀ (Nat.cast_nonneg K) lo 2).trans (by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right sq (sq_nonneg _))
  refine ⟨K,kl,kk,small,?_⟩
  intro u up ub
  rw [ga] at ub
  have root := Real.rpow_le_rpow up ub (by norm_num : (0:ℝ)≤1/4)
  have four : (s^4)^((1:ℝ)/4) = s := by
    rw [← Real.rpow_natCast s 4,← Real.rpow_mul sp.le]; norm_num
  rw [four] at root
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  apply (div_le_div_iff₀ (by exact_mod_cast (show 0<K by omega)) kr).mpr
  have scale : C*s=p/2 := by dsimp [s]; field_simp
  have mult := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root cp.le) kr.le
  rw [scale] at mult; linarith only [mult,kp,hi]

end
end DistinctCycleLengths.Exhaustion
