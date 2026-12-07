module
public import DistinctCycleLengths.V2K14FixedRow
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The fixed spherical charts choose one shared direction, sampled by
normalizing Lebesgue measure in the Euclidean unit ball. Reflection of
the ball gives the exact first moment of every cycle projection. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Finset MeasureTheory Set MetricFamily
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def ball (d : ℕ) := Metric.ball (0 : E d) 1
def reference (d : ℕ) : Measure (E d) :=
  (volume (ball d))⁻¹ • volume.restrict (ball d)

instance reference_probability (d : ℕ) : IsProbabilityMeasure (reference d) := by
  constructor
  rw [reference,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel]
  · exact (Metric.measure_ball_pos _ _ (by norm_num : (0:ℝ)<1)).ne'
  · exact measure_ball_lt_top.ne

def direction {d : ℕ} (x : E d) : E d := ‖x‖⁻¹ • x

theorem direction_measurable {d : ℕ} : Measurable (direction (d := d)) := by
  unfold direction
  fun_prop

theorem direction_norm_le {d : ℕ} (x : E d) : ‖direction x‖ ≤ 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)

def projection {d : ℕ} (v x : E d) : ℝ := inner ℝ v (direction x)

theorem measurable_projection {d : ℕ} (v : E d) : Measurable (projection v) :=
  (continuous_const.inner continuous_id).measurable.comp direction_measurable

theorem projection_bound {d : ℕ} (v x : E d) : ‖projection v x‖ ≤ ‖v‖ :=
  (norm_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left (direction_norm_le x) (norm_nonneg v))

theorem integrable_projection {d : ℕ} (v : E d) : Integrable (projection v) (reference d) :=
  Integrable.mono' (integrable_const ‖v‖) (measurable_projection v).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => projection_bound v x)

theorem integral_projection {d : ℕ} (v : E d) : (∫ x, projection v x ∂reference d) = 0 := by
  let μ : Measure (E d) := volume.restrict (ball d)
  have pre : Neg.neg ⁻¹' (ball d) = ball d := by ext x; simp [ball,Metric.mem_ball,dist_zero_right]
  have mp : MeasurePreserving Neg.neg μ μ := by
    simpa only [pre] using (Measure.measurePreserving_neg (volume : Measure (E d))).restrict_preimage
      (s := ball d) Metric.isOpen_ball.measurableSet
  have odd : (fun x : E d => projection v (-x)) = fun x => -(projection v x) := by
    funext x
    simp [projection,direction]
  have eq := mp.integral_comp (f := Neg.neg) (g := projection v) (Homeomorph.neg _).isClosedEmbedding.measurableEmbedding
  change (∫ x, projection v (-x) ∂μ) = _ at eq
  rw [show (∫ x, projection v (-x) ∂μ) = ∫ x, -(projection v x) ∂μ from congrArg _ odd,
    integral_neg] at eq
  have z : (∫ x, projection v x ∂μ) = 0 := by linarith
  rw [reference,integral_smul_measure]
  change _ • (∫ x, projection v x ∂μ) = 0
  rw [z,smul_zero]

end
end DistinctCycleLengths.V2K14Fixed.Sphere
