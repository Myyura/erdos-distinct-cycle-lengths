module
public import DistinctCycleLengths.V2K14SphereDensity

/-! Certified outer envelopes allow a rational lower and upper bracket for
each Euclidean radius. The inequalities refer directly to Borel measures. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Finset Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def affineImage (a r : ℝ) (q : ℝ → ℝ) := (densityLaw q).map (fun u : ℝ => a+r*u)

theorem affineImage_le {a r : ℝ} (hr : 0 < r) {q H : ℝ → ℝ} (hm : Measurable H)
    (major : ∀ u ∈ Ioo (-1:ℝ) 1, q u ≤ r*H (a+r*u)) :
    affineImage a r q ≤ volume.withDensity (fun x => ENNReal.ofReal (H x)) := by
  let f := fun u : ℝ => a+r*u
  have fm : Measurable f := measurable_const.add (measurable_const.mul measurable_id)
  have changeVol : (volume : Measure ℝ).map f = ENNReal.ofReal r⁻¹ • volume := by
    change (volume : Measure ℝ).map ((a+·) ∘ (r*·)) = _
    rw [← Measure.map_map (measurable_const_add _) (measurable_const_mul _),Real.map_volume_mul_left hr.ne',
      abs_of_pos (inv_pos.mpr hr),Measure.map_smul _ (measurable_const_add _).aemeasurable,map_add_left_eq_self]
  refine Measure.le_iff.mpr fun s hs => ?_
  change (densityLaw q).map f s ≤ _
  rw [Measure.map_apply fm hs,densityLaw,withDensity_apply _ (fm hs),Measure.restrict_restrict (fm hs),
    withDensity_apply _ hs]
  let g := fun y : ℝ => ENNReal.ofReal (H y)
  have gm : Measurable g := ENNReal.measurable_ofReal.comp hm
  calc
    _ ≤ ∫⁻ x in f ⁻¹' s ∩ Ioo (-1:ℝ) 1, ENNReal.ofReal r * g (f x) := by
      apply setLIntegral_mono' ((fm hs).inter measurableSet_Ioo)
      intro x hx
      exact (ENNReal.ofReal_le_ofReal (major x hx.2)).trans_eq (ENNReal.ofReal_mul hr.le)
    _ ≤ ∫⁻ x in f ⁻¹' s, ENNReal.ofReal r * g (f x) := lintegral_mono' (Measure.restrict_mono_set _ inter_subset_left) le_rfl
    _ = ENNReal.ofReal r * ∫⁻ x in s, g x ∂(volume : Measure ℝ).map f := by
      rw [lintegral_const_mul (f := fun x => g (f x)) _ (gm.comp fm),setLIntegral_map hs gm fm]
    _ = ∫⁻ x in s, g x := by
      rw [changeVol,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,
        ← mul_assoc,ENNReal.ofReal_inv_of_pos hr,ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr)
          ENNReal.ofReal_ne_top,one_mul]

def outerThree (a lo hi x : ℝ) := (Icc (a-hi) (a+hi)).indicator (fun _ => 1/(2*lo)) x
def outerFive (a lo hi x : ℝ) := (Icc (a-hi) (a+hi)).indicator (fun z => 3/(4*lo)*(1-((z-a)/hi)^2)) x

theorem outerThree_measurable (a l h : ℝ) : Measurable (outerThree a l h) :=
  measurable_const.indicator measurableSet_Icc

theorem outerFive_measurable (a l h : ℝ) : Measurable (outerFive a l h) :=
  (show Measurable (fun z : ℝ => 3/(4*l)*(1-((z-a)/h)^2)) by fun_prop).indicator measurableSet_Icc

theorem outer_mem {a r H u : ℝ} (rp : 0 ≤ r) (rh : r ≤ H) (hu : u ∈ Ioo (-1:ℝ) 1) :
    a+r*u ∈ Icc (a-H) (a+H) := by
  have h₁ := mul_le_mul_of_nonneg_left hu.1.le rp
  have h₂ := mul_le_mul_of_nonneg_left hu.2.le rp
  exact ⟨by linarith only [h₁,rh],by linarith only [h₂,rh]⟩

theorem bracket_three {a r L H : ℝ} (lp : 0 < L) (lr : L ≤ r) (rh : r ≤ H) :
    affineImage a r densityThree ≤ volume.withDensity (fun x => ENNReal.ofReal (outerThree a L H x)) := by
  apply affineImage_le (lp.trans_le lr) (outerThree_measurable ..)
  intro u hu
  rw [outerThree,indicator_of_mem (outer_mem (lp.le.trans lr) rh hu)]
  unfold densityThree
  field_simp [lp.ne']
  linarith only [lr]

theorem bracket_five {a r L H : ℝ} (lp : 0 < L) (lr : L ≤ r) (rh : r ≤ H) :
    affineImage a r densityFive ≤ volume.withDensity (fun x => ENNReal.ofReal (outerFive a L H x)) := by
  have rp := lp.trans_le lr
  have hp := rp.trans_le rh
  apply affineImage_le rp (outerFive_measurable ..)
  intro u hu
  rw [outerFive,indicator_of_mem (outer_mem rp.le rh hu)]
  unfold densityFive
  rw [add_sub_cancel_left]
  have less : (r*u/H)^2 ≤ u^2 := by
    rw [div_pow,div_le_iff₀ (by positivity : 0 < H^2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ rp.le rh 2)) (sq_nonneg u)]
  have unimodal : 0 ≤ 1-u^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hu.2) (by linarith only [hu.1] : 0<1+u)]
  have pref : 3/4 ≤ r*(3/(4*L)) := by
    field_simp [lp.ne']
    linarith
  calc
    3*(1-u^2)/4 = (3/4)*(1-u^2) := by ring
    _ ≤ (r*(3/(4*L)))*(1-(r*u/H)^2) :=
      mul_le_mul pref (by linarith only [less]) unimodal (by positivity)
    _ = _ := by ring

end
end DistinctCycleLengths.V2K14Fixed.Sphere
