module
public import DistinctCycleLengths.V2K14SphereProfile

/-! Exact spherical-cap probabilities for the three- and five-dimensional
directions. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Finset Set MeasureTheory
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section

theorem tail_ratio {d k : ℕ} [Nontrivial (E d)] (hd : d = 2*k) (hk : k ≠ 0) {t : ℝ}
    (ht : 0 < t) (ho : t < 1) :
    ((reference (d+1)).map (projection (axis d))).real (Ioi t) =
      (∫ x, (sectionSq t x)^k) / (∫ x, (fullSq x)^k) := by
  have full := sliced_volume hd (fullRegion d) (full_measurable _) fullSq full_nonneg
    (full_integral hk).1 (full_section _)
  have c := sliced_volume hd (cap d t) (cap_measurable _ _) (sectionSq t) (section_nonneg ht ho)
    (section_integral hk ht ho).1 (section_eq ht ho)
  have hfull := (split_preserves d).measure_preimage (full_measurable d).nullMeasurableSet
  rw [full_preimage,full] at hfull
  have hcap := (split_preserves d).measure_preimage (cap_measurable d t).nullMeasurableSet
  rw [cap_preimage ht.le,c] at hcap
  have vn : (volume (ball d)).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨(Metric.measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1)).ne',measure_ball_lt_top.ne⟩
  have fn := integral_nonneg (μ := (volume : Measure ℝ)) fun x => pow_nonneg (full_nonneg x) k
  have cn := integral_nonneg (μ := (volume : Measure ℝ)) fun x => pow_nonneg (section_nonneg ht ho x) k
  rw [Measure.real,Measure.map_apply (measurable_projection _) measurableSet_Ioi,reference,
    Measure.smul_apply,Measure.restrict_apply ((measurable_projection _) measurableSet_Ioi),
    hfull,hcap,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal fn,ENNReal.toReal_ofReal cn]
  rw [mul_inv_rev,div_eq_mul_inv]
  field_simp [vn]

private theorem integral_one_sub_sq (a b : ℝ) :
    (∫ x in a..b, 1-x^2) = (b-b^3/3)-(a-a^3/3) := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x^2)
    (continuous_const.intervalIntegrable ..) ((continuous_id.pow 2).intervalIntegrable ..),
    intervalIntegral.integral_const,integral_pow]
  push_cast
  simp only [smul_eq_mul,mul_one]
  ring

private theorem integral_quartic (a b : ℝ) :
    (∫ x in a..b, (1-x^2)^2) = (b-2*b^3/3+b^5/5)-(a-2*a^3/3+a^5/5) := by
  have eq (x : ℝ) : (1-x^2)^2 = 1-2*x^2+x^4 := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_add (f := fun x : ℝ => 1-2*x^2) (g := fun x : ℝ => x^4)
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).intervalIntegrable ..)
    ((continuous_id.pow 4).intervalIntegrable ..),
    intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => 2*x^2)
    (continuous_const.intervalIntegrable ..) ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,integral_pow,integral_pow]
  push_cast
  simp only [smul_eq_mul,mul_one]
  ring

private theorem cone_integral (k : ℕ) (t : ℝ) :
    (∫ x in (0:ℝ)..t, (x^2*(1-t^2)/t^2)^k) = ((1-t^2)/t^2)^k * (t^(2*k+1)/(2*k+1)) := by
  have eq (x : ℝ) : (x^2*(1-t^2)/t^2)^k = ((1-t^2)/t^2)^k*x^(2*k) := by
    rw [pow_mul,← mul_pow]
    congr 1
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  push_cast
  simp

theorem axis_tail_three {t : ℝ} (ht : 0 < t) (ho : t < 1) :
    ((reference 3).map (projection (axis 2))).real (Ioi t) = (1-t)/2 := by
  rw [tail_ratio (k := 1) rfl (by decide) ht ho,(section_integral (k := 1) (by decide) ht ho).2,
    (full_integral (k := 1) (by decide)).2,cone_integral]
  simp only [pow_one,integral_one_sub_sq]
  norm_num
  field_simp [ht.ne']
  ring

theorem axis_tail_five {t : ℝ} (ht : 0 < t) (ho : t < 1) :
    ((reference 5).map (projection (axis 4))).real (Ioi t) = (2-3*t+t^3)/4 := by
  rw [tail_ratio (k := 2) rfl (by decide) ht ho,(section_integral (k := 2) (by decide) ht ho).2,
    (full_integral (k := 2) (by decide)).2,cone_integral,integral_quartic,integral_quartic]
  norm_num
  field_simp [ht.ne']
  ring

end
end DistinctCycleLengths.V2K14Fixed.Sphere
