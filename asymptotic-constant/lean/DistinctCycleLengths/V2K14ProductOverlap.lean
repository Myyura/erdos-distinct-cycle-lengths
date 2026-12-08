module
public import DistinctCycleLengths.V2K14ProductConvolution
public import DistinctCycleLengths.V2K14SphereEnvelope

/-! An upper density for the sum of two spherical projections. Its
trapezoidal profile is the length of intersection of two intervals,
including the zero-overlap and equal-width cases. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.ProductRow
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def flat (height : ℝ≥0∞) (radius : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc (-radius) radius).indicator fun _ => height

theorem measurable_flat (v : ℝ≥0∞) (h : ℝ) : Measurable (flat v h) :=
  measurable_const.indicator measurableSet_Icc

def overlap (a b x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (min a (x+b) - max (-a) (x-b))

theorem interval_convolution (u v : ℝ≥0∞) (a b : ℝ) :
    (volume.withDensity (flat u a)).conv (volume.withDensity (flat v b)) =
      volume.withDensity (fun x => u*v*overlap a b x) := by
  rw [conv_withDensity_eq_lconvolution (measurable_flat u a) (measurable_flat v b)]
  congr 1
  funext x
  let I := Icc (max (-a) (x-b)) (min a (x+b))
  have inter (y : ℝ) : y ∈ I ↔ y ∈ Icc (-a) a ∧ -y+x ∈ Icc (-b) b := by
    simp only [I,mem_Icc,max_le_iff,le_min_iff]
    constructor <;> rintro ⟨⟨h,k⟩,p,q⟩ <;> constructor <;> constructor <;> linarith
  have weight (y : ℝ) :
      flat u a y * flat v b (-y+x) = I.indicator (fun _ => u*v) y := by
    by_cases h : y ∈ Icc (-a) a <;> by_cases k : -y+x ∈ Icc (-b) b
    · simp [flat,h,k, (inter y).mpr ⟨h,k⟩]
    · simp [flat,h,k, show y ∉ I from fun e => k ((inter y).mp e).2]
    · simp [flat,h,k, show y ∉ I from fun e => h ((inter y).mp e).1]
    · simp [flat,h,k, show y ∉ I from fun e => h ((inter y).mp e).1]
  unfold lconvolution
  simp_rw [weight]
  rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc]
  rfl

def bandUpper (l h : ℝ) : Measure ℝ :=
  volume.withDensity (flat (ENNReal.ofReal (1/(2*l))) h)

theorem band_bracket {r l h : ℝ} (pos : 0 < l) (lo : l ≤ r) (hi : r ≤ h) :
    band r ≤ bandUpper l h := by
  have cmp := Sphere.bracket_three (a:=0) pos lo hi
  have eq : (fun x => ENNReal.ofReal (Sphere.outerThree 0 l h x)) =
      flat (ENNReal.ofReal (1/(2*l))) h := by
    funext x
    by_cases hx : x ∈ Icc (-h) h <;> simp [Sphere.outerThree,flat,hx]
  rw [eq] at cmp
  simpa only [Sphere.affineImage,zero_add,band,bandUpper] using cmp

theorem pair_bracket {r s l k a b : ℝ} (lp : 0 < l) (kr : 0 < k)
    (lr : l ≤ r) (ra : r ≤ a) (ks : k ≤ s) (sb : s ≤ b) :
    (band r).conv (band s) ≤ volume.withDensity (fun x =>
      ENNReal.ofReal (1/(2*l))*ENNReal.ofReal (1/(2*k))*overlap a b x) := by
  have : SFinite (band s) := by
    rw [← signed_coin]
    infer_instance
  have : SFinite (bandUpper k b) := by
    unfold bandUpper
    infer_instance
  rw [← interval_convolution]
  exact Measure.map_mono (Measure.prod_mono (band_bracket lp lr ra) (band_bracket kr ks sb))
    (measurable_fst.add measurable_snd)

end
end DistinctCycleLengths.V2K14Fixed.ProductRow
