module
public import DistinctCycleLengths.V2AreaTiles
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Beyond length 40 all rational lines are nonpositive. Only the
integrable exponential remains in the price envelope. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section

theorem tail_lines : lines.all (fun p => decide (0 ≤ p.1 ∧ qAt p 40 ≤ 0)) = true := by
  decide +kernel

theorem tail_eq (t : ℝ) (ht : 40 ≤ t) : hullPrice lines t = exponential t := by
  have aux (ps : List QPoint) (ok : ps.all (fun p => decide (0 ≤ p.1 ∧ qAt p 40 ≤ 0)) = true) :
      hullPrice ps t = exponential t := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
      have hp : (0:ℝ) ≤ p.1 := by exact_mod_cast ok.1.1
      have ht₀ := (Rat.cast_le (K := ℝ)).mpr ok.1.2
      simp only [qAt_cast,atLength,Rat.cast_ofNat,Rat.cast_zero] at ht₀
      change max _ _ = _
      rw [ih ok.2,max_eq_right]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hp) _).trans (ht₀.trans (exp_pos' _).le)
  exact aux lines tail_lines

theorem full_area_of_finite {B : ℝ}
    (finite : (∫ t in (0:ℝ)..40, hullPrice lines t) + (aHigh*endBound.hi:ℚ) ≤ B) :
    IntegrableOn (hullPrice lines) (Ioi 0) ∧ (∫ t in Ioi 0, hullPrice lines t) ≤ B := by
  have c := hull_continuous lines
  have pos (t : ℝ) := (exp_pos' t).le.trans (exponential_le lines t)
  have htail : temperature*exponential 40 ≤ (aHigh*endBound.hi:ℚ) := by
    rw [Rat.cast_mul]
    exact mul_le_mul a_enclosure.2 end_enclosed.2 (exp_pos' _).le
      (temperature_pos.le.trans a_enclosure.2)
  have eventual : ∀ᶠ n : ℕ in atTop, (∫ t in (0:ℝ)..(n:ℝ),hullPrice lines t) ≤ B := by
    filter_upwards [eventually_ge_atTop 40] with n hn
    have hn' : (40:ℝ) ≤ n := by exact_mod_cast hn
    have same : (∫ t in (40:ℝ)..(n:ℝ), hullPrice lines t) = ∫ t in (40:ℝ)..(n:ℝ), exponential t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hn']; exact fun t ht => tail_eq t ht.1
    rw [←intervalIntegral.integral_add_adjacent_intervals (b := (40:ℝ)) (c.intervalIntegrable ..)
      (c.intervalIntegrable ..),same,exponential_integral]
    exact (add_le_add_right ((mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos' _).le) temperature_pos.le).trans htail) _).trans finite
  have int : IntegrableOn (hullPrice lines) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B 0
      (fun n : ℕ => (c.intervalIntegrable (μ := volume) 0 (n:ℝ)).1) tendsto_natCast_atTop_atTop
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pos _)] using eventual
  exact ⟨int,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_natCast_atTop_atTop) eventual⟩

end
end DistinctCycleLengths.V2.TwoState.Hull
