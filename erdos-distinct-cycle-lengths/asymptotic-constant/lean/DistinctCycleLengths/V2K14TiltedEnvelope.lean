module
public import DistinctCycleLengths.V2K14AffineDensity
public import DistinctCycleLengths.V2K14TiltedCycle

/-! Rational radius bounds for the tilted row. The positive part of the
linear factor clips the enlarged interval at its zero, as in Appendix A. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.TiltedRow
open Set MeasureTheory MetricFamily Finset Sphere ProductRow
open scoped ENNReal
noncomputable section

def outerDensity (l h k y : ℝ) : ℝ≥0∞ :=
  flat (ENNReal.ofReal (1/(2*l))) h y * ENNReal.ofReal (1+k*y)

theorem measurable_outer (l h k : ℝ) : Measurable (outerDensity l h k) :=
  (measurable_flat _ _).mul (ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul measurable_id)))

theorem bracket_tilt {ρ l h : ℝ} (lp : 0<l) (small : l≤ρ) (large : ρ≤h) (k : ℝ) :
    (band ρ).withDensity (fun y : ℝ => ENNReal.ofReal (1+k*y)) ≤
      volume.withDensity (outerDensity l h k) := by
  let q := fun y : ℝ => ENNReal.ofReal (1+k*y)
  have mq : Measurable q := ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul measurable_id))
  change _ ≤ volume.withDensity (flat (ENNReal.ofReal (1/(2*l))) h * q)
  rw [withDensity_mul volume (measurable_flat _ _) mq]
  apply Measure.le_iff.mpr
  intro s hs
  rw [withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono' (Measure.restrict_mono_measure (band_bracket lp small large) s) le_rfl

theorem physical_upper {r : TiltedRow} (valid : r.valid) (C : Finset (Fin r.base.edges))
    {l h : ℝ} (lp : 0<l) (small : l≤‖velocity r C‖) (large : ‖velocity r C‖≤h) :
    r.law.map (lengthOn C) ≤ ENNReal.ofReal r.base.weight •
      volume.withDensity (scaleDensity r.sphere.factor (∑ e ∈ C,r.sphere.center e)
        (outerDensity l h (tiltSlope r.b (velocity r C)))) := by
  rw [cycle r valid C]
  have rb := valid
  simp only [TiltedRow.valid,SphereRow.valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at rb
  have fp : 0 < r.sphere.factor := div_pos (by norm_num [AffineRow.scale]) (Nat.cast_pos.mpr (by tauto))
  have m := mapped_dominated fp (∑ e ∈ C,r.sphere.center e) _ (measurable_outer l h _)
    (bracket_tilt lp small large (tiltSlope r.b (velocity r C)))
  apply Measure.le_iff.mpr
  intro s hs
  exact mul_le_mul_right (Measure.le_iff.mp m s hs) _

end
end DistinctCycleLengths.V2K14Fixed.TiltedRow
