module
public import DistinctCycleLengths.V2K14ProductOverlap

/-! A signed uniform coordinate contributes a box of radius equal to its
absolute value. Convolving a density with another box integrates over a
sliding interval. A vanishing coordinate contributes a unit point mass. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.ProductRow
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem band_zero : band 0 = Measure.dirac 0 := by
  rw [← signed_coin]
  simp [Measure.map_const]

theorem band_nonzero (a : ℝ) (ha : a ≠ 0) :
    band a = bandUpper |a| |a| := by
  have diff : -a ≠ a := by intro e; apply ha; linarith
  have eq : (fun t => a*coin t) =ᵐ[V2Affine.unitLaw] V2Affine.affine (-a) a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
    simp only [coin,V2Affine.affine,max_eq_right hx.1.le,min_eq_right hx.2.le]
    ring
  rw [← signed_coin,Measure.map_congr eq,V2Affine.uniform_affine diff,bandUpper,flat,
    withDensity_indicator measurableSet_Icc, withDensity_const]
  have low : min (-a) a = -|a| := by rcases le_total 0 a with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
  have high : max (-a) a = |a| := by rcases le_total 0 a with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
  have denom : |(a - -a)⁻¹| = 1/(2*|a|) := by
    rw [show a - -a = 2*a by ring,abs_inv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),one_div]
  rw [low,high,denom,restrict_Ioo_eq_restrict_Icc]

theorem convolution_box (q : ℝ → ℝ≥0∞) (hq : Measurable q) (a : ℝ) (v : ℝ≥0∞) :
    (volume.withDensity q).conv (volume.withDensity (flat v a)) =
    volume.withDensity (fun x => (∫⁻ z in Icc (x-a) (x+a), q z)*v) := by
  rw [conv_withDensity_eq_lconvolution hq (measurable_flat v a)]
  congr 1
  funext x
  have w (y : ℝ) : q y * flat v a (-y+x) =
      (Icc (x-a) (x+a)).indicator (fun z => q z*v) y := by
    have eq : -y+x ∈ Icc (-a) a ↔ y ∈ Icc (x-a) (x+a) := by
      simp only [mem_Icc]
      constructor <;> intro ⟨h,k⟩ <;> constructor <;> linarith
    by_cases h : y ∈ Icc (x-a) (x+a)
    · rw [indicator_of_mem h]
      simp [flat,eq.mpr h]
    · rw [indicator_of_notMem h]
      simp [flat,mt eq.mp h]
  unfold lconvolution
  simp_rw [w]
  rw [lintegral_indicator measurableSet_Icc,lintegral_mul_const'' v hq.aemeasurable]

end
end DistinctCycleLengths.V2K14Fixed.ProductRow
