module
public import DistinctCycleLengths.V2K14SphereMoments
public import DistinctCycleLengths.V2K14SphereRow

/-! The linearly tilted sphere is sampled with density 1 + b·ω. Its mean
cost records the covariance correction, separately for every physical edge. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset Set MeasureTheory MetricFamily Sphere
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section

namespace Sphere
def tilted (b : E 3) : Measure (E 3) :=
  (reference 3).withDensity fun x => ENNReal.ofReal (1+projection b x)

theorem weight_nonneg {b : E 3} (hb : ‖b‖ ≤ 1) (x : E 3) : 0 ≤ 1+projection b x := by
  have bd := projection_bound b x
  rw [Real.norm_eq_abs] at bd
  linarith only [hb,bd,neg_abs_le (projection b x)]

theorem tilted_prob {b : E 3} (hb : ‖b‖ ≤ 1) : IsProbabilityMeasure (tilted b) := by
  constructor
  rw [tilted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1 + projection b x) ((integrable_const (1:ℝ)).add (integrable_projection _))
      (Filter.Eventually.of_forall (weight_nonneg hb))]
  simp [integral_add (integrable_const (1:ℝ)) (integrable_projection _),integral_projection]

theorem tilted_mean {b : E 3} (hb : ‖b‖ ≤ 1) (v : E 3) :
    (∫ x, projection v x ∂tilted b) = inner ℝ b v /3 := by
  have hm : Measurable (fun x => ENNReal.ofReal (1+projection b x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_projection b))
  rw [tilted,integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg hb _),smul_eq_mul,add_mul,one_mul]
  rw [integral_add (integrable_projection _) (product_integrable _ _),integral_projection,zero_add,covariance]

end Sphere

structure TiltedRow where
  base : AffineRow
  shifts : List (List ℤ)
  tilt : Vector ℚ 3

abbrev TiltedRow.sphere (t : TiltedRow) : SphereRow := ⟨t.base,3,t.shifts⟩
def TiltedRow.b (t : TiltedRow) : E 3 := WithLp.toLp 2 fun i : Fin 3 => (t.tilt[i]:ℝ)
def TiltedRow.law (t : TiltedRow) := ENNReal.ofReal t.base.weight • (tilted t.b).map t.sphere.metric

def TiltedRow.valid (t : TiltedRow) : Bool :=
  t.sphere.valid && decide ((∑ i : Fin 3, (t.tilt[i])^2) ≤ 1)

theorem TiltedRow.bound (t : TiltedRow) (h : t.valid = true) : ‖t.b‖ ≤ 1 := by
  simp only [TiltedRow.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs : ‖t.b‖^2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 3, (t.tilt[i]:ℝ)^2) ≤ 1
    exact_mod_cast h.2
  nlinarith only [hs]

theorem TiltedRow.mass_eq (t : TiltedRow) (h : t.valid = true) :
    t.law.real Set.univ = t.base.weight := by
  let _ := tilted_prob (t.bound h)
  simp [TiltedRow.law,Measure.real,Measure.map_apply t.sphere.measurable_metric MeasurableSet.univ,
    t.base.weight_nonnegative]

def TiltedRow.rawCost (t : TiltedRow) : ℚ := ∑ e : Fin t.base.edges,
  ((t.base.weights[e.val].1:ℚ) + (∑ i : Fin 3, t.tilt[i]*(t.sphere.entry e.val i.val:ℚ))/3)

theorem TiltedRow.mean_cost (t : TiltedRow) (h : t.valid = true) :
    (∫ x, lengthOn univ x ∂t.law) = t.base.weight * (t.sphere.factor * t.rawCost) := by
  let _ := tilted_prob (t.bound h)
  rw [TiltedRow.law,integral_smul_measure,ENNReal.toReal_ofReal t.base.weight_nonnegative,smul_eq_mul,
    integral_map t.sphere.measurable_metric.aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [t.sphere.length_metric]
  have integ (v : E 3) : Integrable (projection v) (tilted t.b) :=
    Integrable.mono' (integrable_const ‖v‖) (measurable_projection v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => projection_bound v x)
  rw [integral_const_mul,integral_add (integrable_const _) (integ _),integral_const,tilted_mean (t.bound h),
    probReal_univ,one_smul,inner_sum,sum_div,← sum_add_distrib]
  congr 2
  unfold rawCost
  push_cast
  apply sum_congr rfl
  intro e _
  simp [SphereRow.center,SphereRow.vector,TiltedRow.sphere,TiltedRow.b,PiLp.inner_apply,
    RCLike.inner_apply,mul_comm]

theorem TiltedRow.admissible (t : TiltedRow) (h : t.valid = true) :
    IsFiniteMeasure t.law ∧ (∀ᵐ x ∂t.law, ∀ e, 0 < x e) ∧ Integrable (lengthOn univ) t.law := by
  let _ := tilted_prob (t.bound h)
  have ok : t.sphere.valid = true := by
    simp only [TiltedRow.valid,Bool.and_eq_true] at h
    exact h.1
  refine ⟨@Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map (tilted t.b) t.sphere.metric) _
    ENNReal.ofReal_ne_top,?_,?_⟩
  · apply Measure.ae_smul_measure
    apply (ae_map_iff t.sphere.measurable_metric.aemeasurable ?_).mpr
    · exact Filter.Eventually.of_forall (t.sphere.physical ok)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable t.sphere.measurable_metric.aemeasurable).mpr
    simp only [Function.comp_def,t.sphere.length_metric]
    exact ((integrable_const _).add (Integrable.mono' (integrable_const ‖∑ e,t.sphere.vector e‖)
      (measurable_projection _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => projection_bound _ x))).const_mul _

end
end DistinctCycleLengths.V2K14Fixed
