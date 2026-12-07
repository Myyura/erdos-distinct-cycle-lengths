module
public import DistinctCycleLengths.V2K14SphereTail

/-! A symmetric probability distribution is determined by its positive
tails. Apply this to the normalized Lebesgue density of each spherical projection. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem symmetric_tail_ext (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (mu : MeasurePreserving Neg.neg μ μ) (nu : MeasurePreserving Neg.neg ν ν)
    (tails : ∀ t : ℝ, 0 < t → μ (Ioi t) = ν (Ioi t)) : μ = ν := by
  have zero : μ (Ioi 0) = ν (Ioi 0) := by
    let s (n : ℕ) := Ioi (1/(n+1:ℝ))
    have inc : Monotone s := by
      intro a b h
      exact Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h))
    have all : (⋃ n, s n) = Ioi 0 := by
      ext x
      simp only [mem_iUnion,mem_Ioi,s]
      constructor
      · rintro ⟨n,hn⟩
        exact lt_trans (by positivity) hn
      · exact exists_nat_one_div_lt
    rw [← all,inc.measure_iUnion,inc.measure_iUnion]
    exact iSup_congr fun n => tails _ (by positivity)
  have nonneg (a : ℝ) (ha : 0 ≤ a) : μ (Ioi a) = ν (Ioi a) := by
    rcases ha.eq_or_lt with h|h
    · simpa only [← h] using zero
    · exact tails _ h
  have pos : μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
    have localEq (a : ℝ) : (μ.restrict (Ioi 0)) (Ioi a) = (ν.restrict (Ioi 0)) (Ioi a) := by
      simp only [Measure.restrict_apply measurableSet_Ioi,Ioi_inter_Ioi]
      exact nonneg _ (le_sup_right)
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [← Ioi_sdiff_Ioi,measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet (by finiteness),
      measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet (by finiteness),localEq,localEq]
  apply Measure.ext_of_Iic
  intro a
  by_cases ha : 0 ≤ a
  · rw [← compl_Ioi,measure_compl measurableSet_Ioi (by finiteness),measure_compl measurableSet_Ioi (by finiteness),
      nonneg a ha,measure_univ,measure_univ]
  · have refl (ρ : Measure ℝ) (h : MeasurePreserving Neg.neg ρ ρ) : ρ (Iic a) = ρ (Ici (-a)) := by
      have pre : Neg.neg ⁻¹' Iic a = Ici (-a) := by ext x; change -x ≤ a ↔ -a ≤ x; constructor <;> intro h <;> linarith
      rw [← h.measure_preimage (s := Iic a) measurableSet_Iic.nullMeasurableSet,pre]
    rw [refl _ mu,refl _ nu]
    have sub : Ici (-a) ⊆ Ioi 0 := fun _ h => lt_of_lt_of_le (by linarith : 0 < -a) h
    simpa only [Measure.restrict_apply measurableSet_Ici,inter_eq_left.mpr sub] using
      congrArg (fun m : Measure ℝ => m (Ici (-a))) pos

def axisLaw (d : ℕ) := (reference (d+1)).map (projection (axis d))

instance axis_prob d : IsProbabilityMeasure (axisLaw d) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_projection _).aemeasurable).mpr inferInstance

theorem axis_symmetric d : MeasurePreserving Neg.neg (axisLaw d) (axisLaw d) := by
  refine ⟨measurable_neg,?_⟩
  have sign : Neg.neg ∘ projection (axis d) = projection (-(axis d)) := by funext x; simp [projection]
  rw [axisLaw,Measure.map_map measurable_neg (measurable_projection _),sign,same_norm_law (u := -(axis d)) (v := axis d) (norm_neg _)]

theorem axis_above d {t : ℝ} (ht : 1 ≤ t) : axisLaw d (Ioi t) = 0 := by
  have no : projection (axis d) ⁻¹' Ioi t = ∅ := by
    ext x
    have h := projection_bound (axis d) x
    have unit : ‖axis d‖ = 1 := by simp [axis]
    rw [Real.norm_eq_abs,unit] at h
    exact iff_false_intro ((le_abs_self _).trans (h.trans ht)).not_gt
  rw [axisLaw,Measure.map_apply (measurable_projection _) measurableSet_Ioi,no,measure_empty]

def densityLaw (q : ℝ → ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo (-1:ℝ) 1)).withDensity fun x => ENNReal.ofReal (q x)

theorem density_symmetric {q : ℝ → ℝ} (c : Continuous q) (even : ∀ x, q (-x) = q x) :
    MeasurePreserving Neg.neg (densityLaw q) (densityLaw q) := by
  have pre : Neg.neg ⁻¹' Ioo (-1:ℝ) 1 = Ioo (-1) 1 := by
    ext x
    change (-1 < -x ∧ -x < 1) ↔ (-1 < x ∧ x < 1)
    constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  have mp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (s := Ioo (-1) 1) measurableSet_Ioo
  rw [pre] at mp
  refine ⟨measurable_neg,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs,densityLaw,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs]
  simpa only [Function.comp_apply,even] using mp.setLIntegral_comp_preimage hs (ENNReal.measurable_ofReal.comp c.measurable)

theorem density_interval {q : ℝ → ℝ} (c : Continuous q) (nonneg : ∀ x ∈ Ioo (-1:ℝ) 1, 0 ≤ q x)
    {a b : ℝ} (h : a ≤ b) (sub : Ioo a b ⊆ Ioo (-1:ℝ) 1) :
    densityLaw q (Ioo a b) = ENNReal.ofReal (∫ x in a..b,q x) := by
  have integ : IntegrableOn q (Ioo a b) := c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] q :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => nonneg _ (sub hx)
  rw [densityLaw,withDensity_apply _ measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr sub,
    ← ofReal_integral_eq_lintegral_ofReal integ nn,restrict_Ioo_eq_restrict_Ioc,intervalIntegral.integral_of_le h]

theorem density_tail {q : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    densityLaw q (Ioi t) = densityLaw q (Ioo t 1) := by
  have cap : Ioi t ∩ Ioo (-1:ℝ) 1 = Ioo t 1 := by ext x; change (t<x ∧ -1<x ∧ x<1) ↔ t<x ∧ x<1; grind
  rw [densityLaw,withDensity_apply _ measurableSet_Ioi,withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioo,cap,
    inter_eq_left.mpr (by intro x hx; exact ⟨by linarith only [ht,hx.1],hx.2⟩)]

theorem density_full (q : ℝ → ℝ) : densityLaw q univ = densityLaw q (Ioo (-1:ℝ) 1) := by
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,withDensity_apply _ measurableSet_Ioo,Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Ioo,inter_self]

end
end DistinctCycleLengths.V2K14Fixed.Sphere
