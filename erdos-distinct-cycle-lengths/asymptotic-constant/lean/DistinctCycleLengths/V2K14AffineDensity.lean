module
public import DistinctCycleLengths.V2K14ProductBox

/-! Changing from a native length coordinate to physical length preserves
Borel upper bounds and introduces the reciprocal dilation in the density. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def scaleDensity (a b : ℝ) (q : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal a⁻¹ * q (x/a-b)

theorem map_density {a : ℝ} (ha : 0 < a) (b : ℝ) (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    (volume.withDensity q).map (fun t : ℝ => a*(b+t)) = volume.withDensity (scaleDensity a b q) := by
  let f := fun t : ℝ => a*(b+t)
  let g := fun x : ℝ => x/a-b
  have mf : Measurable f := measurable_const.mul (measurable_const.add measurable_id)
  have mg : Measurable g := (measurable_id.div_const _).sub_const _
  have inverse (t : ℝ) : g (f t) = t := by dsimp [g,f]; field_simp [ha.ne']; ring
  have vol : (volume : Measure ℝ).map f = ENNReal.ofReal a⁻¹ • volume := by
    change (volume : Measure ℝ).map ((a*·) ∘ (b+·)) = _
    rw [← Measure.map_map (measurable_const_mul _) (measurable_const_add _), map_add_left_eq_self,
      Real.map_volume_mul_left ha.ne',abs_of_pos (inv_pos.mpr ha)]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply mf hs,withDensity_apply _ (mf hs),withDensity_apply _ hs]
  calc
    _ = ∫⁻ t in f ⁻¹' s, q (g (f t)) := by simp only [inverse]
    _ = ∫⁻ x in s, q (g x) ∂(volume : Measure ℝ).map f :=
      (setLIntegral_map hs (hq.comp mg) mf).symm
    _ = ∫⁻ x in s, scaleDensity a b q x := by
      rw [vol,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
      exact (lintegral_const_mul _ (hq.comp mg)).symm

theorem mapped_dominated {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (b : ℝ) (q : ℝ → ℝ≥0∞) (hq : Measurable q) (bound : μ ≤ volume.withDensity q) :
    μ.map (fun t : ℝ => a*(b+t)) ≤ volume.withDensity (scaleDensity a b q) := by
  rw [← map_density ha b q hq]
  exact Measure.map_mono bound (measurable_const.mul (measurable_const.add measurable_id))

end
end DistinctCycleLengths.V2K14Fixed
