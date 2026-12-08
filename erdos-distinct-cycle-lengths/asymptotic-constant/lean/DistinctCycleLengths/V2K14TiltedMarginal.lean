module
public import DistinctCycleLengths.V2K14Tilted
public import DistinctCycleLengths.V2K14ProductConvolution

/-! Conditioning a linearly tilted sphere on a single projection.
Reflection in the perpendicular bisector of the transverse component
preserves the projected coordinate and reverses that component. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

theorem transverse_integral (v w : E 3) (orth : inner ℝ w v = 0) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫ x in projection v ⁻¹' s, projection w x ∂reference 3 = 0 := by
  let R := (ℝ ∙ w)ᗮ.reflection
  have fixed : R v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr orth
  have flip : R w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have keep (x : E 3) : projection v (R x) = projection v x := by
    simpa only [fixed] using projection_rotate R v x
  have neg (x : E 3) : projection w (R x) = -projection w x := by
    have h := projection_rotate R w x
    rw [flip,projection,inner_neg_left] at h
    exact neg_eq_iff_eq_neg.mp h
  let region := projection v ⁻¹' s
  have meas : MeasurableSet region := measurable_projection v hs
  have same : R ⁻¹' region = region := by ext x; change projection v (R x) ∈ s ↔ projection v x ∈ s; rw [keep]
  have mp := (rotate_reference R).restrict_preimage (s:=region) meas
  rw [same] at mp
  have eq := mp.integral_comp (g:=projection w) R.toHomeomorph.isClosedEmbedding.measurableEmbedding
  change (∫ x in region, projection w (R x) ∂reference 3) = _ at eq
  simp_rw [neg] at eq
  rw [integral_neg] at eq
  exact neg_eq_self.mp eq

theorem tilted_set (b : E 3) (hb : ‖b‖ ≤ 1) (s : Set (E 3)) (hs : MeasurableSet s) :
    tilted b s = ENNReal.ofReal (∫ x in s, 1+projection b x ∂reference 3) := by
  rw [tilted,withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (((integrable_const (1:ℝ)).add (integrable_projection b)).integrableOn)
    (Filter.Eventually.of_forall (weight_nonneg hb))).symm

theorem tilt_along_projection (b v : E 3) (k : ℝ) (hb : ‖b‖ ≤ 1) (hk : ‖k • v‖ ≤ 1)
    (orth : inner ℝ (b - k • v) v = 0) :
    (tilted b).map (projection v) = (tilted (k • v)).map (projection v) := by
  apply Measure.ext
  intro s hs
  have m := measurable_projection v hs
  rw [Measure.map_apply (measurable_projection _) hs,Measure.map_apply (measurable_projection _) hs,
    tilted_set _ hb _ m,tilted_set _ hk _ m]
  congr 1
  have eq : (fun x => 1+projection b x) =
      fun x => (1+projection (k • v) x) + projection (b-k • v) x := by
    funext x
    simp only [projection,inner_sub_left]
    ring
  rw [eq,integral_add (f:=fun x => 1+projection (k • v) x) (g:=projection (b-k • v)) (((integrable_const (1:ℝ)).add (integrable_projection _)).integrableOn)
    (integrable_projection _).integrableOn,transverse_integral _ _ orth s hs,add_zero]

theorem parallel_tilt (v : E 3) (k : ℝ) :
    (tilted (k • v)).map (projection v) =
    ((reference 3).map (projection v)).withDensity (fun y : ℝ => ENNReal.ofReal (1+k*y)) := by
  apply Measure.ext
  intro s hs
  have wf : Measurable (fun y : ℝ => ENNReal.ofReal (1+k*y)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul measurable_id))
  rw [tilted,Measure.map_apply (measurable_projection _) hs,withDensity_apply _ ((measurable_projection _) hs),
    withDensity_apply _ hs,setLIntegral_map hs wf (measurable_projection _)]
  simp only [projection,real_inner_smul_left]

def tiltSlope (b v : E 3) := inner ℝ b v / ‖v‖^2

theorem projected_tilt (b v : E 3) (hb : ‖b‖ ≤ 1) :
    (tilted b).map (projection v) =
    (ProductRow.band ‖v‖).withDensity (fun y : ℝ => ENNReal.ofReal (1+tiltSlope b v*y)) := by
  let k := tiltSlope b v
  have orth : inner ℝ (b-k • v) v = 0 := by
    rcases eq_or_ne v 0 with rfl|hv
    · simp
    · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      dsimp [k,tiltSlope]
      field_simp [(norm_ne_zero_iff.mpr hv)]
      ring
  have bound : ‖k • v‖ ≤ 1 := by
    rcases eq_or_ne v 0 with rfl|hv
    · simp
    · have pos := norm_pos_iff.mpr hv
      have eq : ‖k • v‖ = |inner ℝ b v|/‖v‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        dsimp [k,tiltSlope]
        rw [abs_div,abs_of_nonneg (sq_nonneg ‖v‖)]
        field_simp [pos.ne']
      rw [eq]
      exact (div_le_iff₀ pos).mpr (by
        simpa only [one_mul] using (abs_real_inner_le_norm b v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  rw [tilt_along_projection b v k hb bound orth,parallel_tilt,
    radial_law (d:=2) v,axis_density_three]
  rfl

end
end DistinctCycleLengths.V2K14Fixed.Sphere
