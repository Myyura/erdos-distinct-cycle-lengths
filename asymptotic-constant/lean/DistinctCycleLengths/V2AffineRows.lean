module
public import DistinctCycleLengths.MetricFamilies
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The joint affine edge law from Supplement A. A single parameter is
shared by all edges, including those with decreasing lengths. -/
@[expose] public section
namespace DistinctCycleLengths.V2Affine
open Set Finset MeasureTheory MetricFamily
open scoped ENNReal Classical
noncomputable section

def unitLaw : Measure ℝ := volume.restrict (Ioo 0 1)
def affine (a b z : ℝ) := a + (b-a)*z
def metric {m} (a b : Fin m → ℝ) (z : ℝ) (e : Fin m) := affine (a e) (b e) z
def law {m} (w : ℝ) (a b : Fin m → ℝ) := ENNReal.ofReal w • unitLaw.map (metric a b)
def intervalLaw (w a b : ℝ) :=
  ENNReal.ofReal w • (ENNReal.ofReal |(b-a)⁻¹| • volume.restrict (Ioo (min a b) (max a b)))

theorem measurable_metric {m} (a b : Fin m → ℝ) : Measurable (metric a b) :=
  Measurable.of_eval (fun _ => measurable_const.add (measurable_const.mul measurable_id))

theorem length_metric {m} (s : Finset (Fin m)) (a b : Fin m → ℝ) (z : ℝ) :
    lengthOn s (metric a b z) = affine (lengthOn s a) (lengthOn s b) z := by
  simp [metric, affine, lengthOn, sum_add_distrib, ← sum_mul, sum_sub_distrib]

theorem uniform_affine {a b : ℝ} (ne : a ≠ b) :
    unitLaw.map (affine a b) = ENNReal.ofReal |(b-a)⁻¹| • volume.restrict (Ioo (min a b) (max a b)) := by
  have hm : Measurable (affine a b) := measurable_const.add (measurable_const.mul measurable_id)
  have pre : (affine a b) ⁻¹' Ioo (min a b) (max a b) = Set.Ioo 0 1 := by
    ext z
    change (min a b < a+(b-a)*z ∧ a+(b-a)*z < max a b) ↔ 0 < z ∧ z < 1
    rcases ne.lt_or_gt with h|h
    · rw [min_eq_left h.le, max_eq_right h.le]
      have he : b = a+(b-a)*1 := by ring
      nth_rw 3 [he]
      have hpos := sub_pos.mpr h
      constructor
      · rintro ⟨hl,hh⟩
        exact ⟨(mul_pos_iff_of_pos_left hpos).mp (by linarith),
          (mul_lt_mul_iff_right₀ hpos).mp (by linarith)⟩
      · rintro ⟨hl,hh⟩
        exact ⟨by linarith [mul_pos hpos hl], by linarith [mul_lt_mul_of_pos_left hh hpos]⟩
    · rw [min_eq_right h.le, max_eq_left h.le]
      have hpos := sub_pos.mpr h
      constructor
      · rintro ⟨hl,hh⟩
        exact ⟨(mul_pos_iff_of_pos_left hpos).mp (by nlinarith only [hh]),
          (mul_lt_mul_iff_right₀ hpos).mp (by nlinarith only [hl])⟩
      · rintro ⟨hl,hh⟩
        exact ⟨by nlinarith only [mul_lt_mul_of_pos_left hh hpos],
          by nlinarith only [mul_pos hpos hl]⟩
  have full : (volume : Measure ℝ).map (affine a b) = ENNReal.ofReal |(b-a)⁻¹| • volume := by
    change (volume : Measure ℝ).map ((a + ·) ∘ ((b-a) * ·)) = _
    rw [← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      Real.map_volume_mul_left (sub_ne_zero.mpr ne.symm), Measure.map_smul _ (measurable_const_add _).aemeasurable,
      map_add_left_eq_self]
  unfold unitLaw
  rw [← pre, ← Measure.restrict_map hm measurableSet_Ioo, full, Measure.restrict_smul]

theorem cycle_marginal {m} (w : ℝ) (a b : Fin m → ℝ) (s : Finset (Fin m))
    (ne : lengthOn s a ≠ lengthOn s b) :
    (law w a b).map (lengthOn s) = intervalLaw w (lengthOn s a) (lengthOn s b) := by
  rw [law, Measure.map_smul _ (measurable_lengthOn _).aemeasurable,
    Measure.map_map (measurable_lengthOn _) (measurable_metric _ _)]
  have eqn : lengthOn s ∘ metric a b = affine (lengthOn s a) (lengthOn s b) := funext (length_metric s a b)
  rw [eqn, uniform_affine ne, intervalLaw]

theorem mean_cost {m} (w : ℝ) (hw : 0 ≤ w) (a b : Fin m → ℝ) :
    (∫ x, lengthOn univ x ∂law w a b) = w*(lengthOn univ a + lengthOn univ b)/2 := by
  rw [law, integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul,
    integral_map (measurable_metric _ _).aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [length_metric]
  rw [unitLaw, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  unfold affine
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => lengthOn univ a)
    (g := fun z : ℝ => (lengthOn univ b - lengthOn univ a)*z) (continuous_const.intervalIntegrable ..)
    ((continuous_const.mul continuous_id).intervalIntegrable ..), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp
  ring

instance unitLaw_finite : IsFiniteMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Ioo]

theorem law_mass {m} (w : ℝ) (a b : Fin m → ℝ) : law w a b Set.univ = ENNReal.ofReal w := by
  simp [law, Measure.map_apply (measurable_metric _ _) MeasurableSet.univ, unitLaw, Real.volume_Ioo]

theorem law_positive {m} (w : ℝ) (a b : Fin m → ℝ) (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) :
    ∀ᵐ x ∂law w a b, ∀ e, 0 < x e := by
  apply Measure.ae_smul_measure
  apply (ae_map_iff (measurable_metric _ _).aemeasurable ?_).mpr
  · have h := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
    filter_upwards [h] with z hz e
    change 0 < a e+(b e-a e)*z
    nlinarith only [mul_pos (ha e) (sub_pos.mpr hz.2), mul_pos (hb e) hz.1]
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))

theorem law_integrable {m} (w : ℝ) (a b : Fin m → ℝ) : Integrable (lengthOn univ) (law w a b) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable (measurable_metric _ _).aemeasurable).mpr
  simp only [Function.comp_def, length_metric, unitLaw, restrict_Ioo_eq_restrict_Ioc]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
  exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable ..

end
end DistinctCycleLengths.V2Affine
