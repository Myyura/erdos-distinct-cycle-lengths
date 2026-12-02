module

public import DistinctCycleLengths.MeshPoissonIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The exponential prototype for Lemma 3.2. Convolution by one independent
unit exponential sends the integer-shape Erlang density to the next shape. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open MeasureTheory Set Poisson
open scoped ENNReal MeasureTheory Classical
noncomputable section

def density (j : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if 0<t then ENNReal.ofReal (mass t j) else 0

def erlang (j : ℕ) : Measure ℝ := volume.withDensity (density j)

theorem measurable_density (j : ℕ) : Measurable (density j) := by
  unfold density
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  unfold mass; fun_prop

private theorem constant_product (j : ℕ) (t x : ℝ) :
    mass t j * mass (-t+x) 0 = (Real.exp (-x)/j.factorial)*t^j := by
  have eq : Real.exp (-t) * Real.exp (-(-t+x)) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [mass,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  rw [← eq]
  ring

theorem convolution_density (j : ℕ) (x : ℝ) :
    (density j ⋆ₗ density 0) x = density (j+1) x := by
  let c := Real.exp (-x)/(j.factorial:ℝ)
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have inside (t : ℝ) : density j t * density 0 (-t+x) =
      (Ioo 0 x).indicator (fun t => ENNReal.ofReal (c*t^j)) t := by
    by_cases ht : 0<t
    · by_cases hx : t<x
      · have hp : 0 < -t+x := by linarith
        simp only [density,ht,hp,ite_true,indicator_of_mem (show t ∈ Ioo 0 x from ⟨ht,hx⟩),
          ← ENNReal.ofReal_mul (mass_nonneg ht.le j),constant_product,c]
      · have hp : ¬ 0 < -t+x := by linarith
        simp [density,ht,hp,indicator_of_notMem (show t ∉ Ioo 0 x from fun h => hx h.2)]
    · simp [density,ht]
  rw [lconvolution_def]
  simp_rw [inside]
  rw [lintegral_indicator measurableSet_Ioo]
  by_cases hx : 0<x
  · have integ : IntegrableOn (fun t : ℝ => c*t^j) (Ioo 0 x) :=
      ((continuous_const.mul (continuous_pow j)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have pos : 0 ≤ᵐ[volume.restrict (Ioo 0 x)] (fun t : ℝ => c*t^j) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using mul_nonneg cp (pow_nonneg ht.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal integ pos,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.le,intervalIntegral.integral_const_mul,integral_pow]
    simp only [density,hx,ite_true,zero_pow (Nat.succ_ne_zero j),sub_zero]
    congr 1
    simp only [mass,c,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  · simp [density,hx]

theorem erlang_add_exp (j : ℕ) : (erlang j).conv (erlang 0) = erlang (j+1) := by
  unfold erlang
  rw [conv_withDensity_eq_lconvolution (measurable_density j) (measurable_density 0)]
  exact congrArg volume.withDensity (funext (convolution_density j))

theorem density_indicator (j : ℕ) : density j = (Ioi 0).indicator (fun t => ENNReal.ofReal (mass t j)) := by
  ext t; by_cases ht : 0<t <;> simp [density,ht]

instance erlang_probability (j : ℕ) : IsProbabilityMeasure (erlang j) := by
  constructor
  rw [erlang,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,density_indicator,
    lintegral_indicator measurableSet_Ioi]
  have ig : IntegrableOn (fun t : ℝ => mass t j) (Ioi 0) := by simpa using slot_integrable (k:=1) zero_lt_one j
  have pos : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t : ℝ => mass t j) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using mass_nonneg ht.le _
  rw [← ofReal_integral_eq_lintegral_ofReal ig pos]
  simpa using congrArg ENNReal.ofReal (slot_integral (k:=1) zero_lt_one j)

theorem density_pos_ae : ∀ᵐ t ∂erlang 0, 0<t := by
  rw [erlang,ae_withDensity_iff (measurable_density 0)]
  exact .of_forall (fun t h => by by_contra hn; simp [density,hn] at h)

theorem exp_mean :
    Integrable (fun x : ℝ => x) (erlang 0) ∧ ∫ x, x ∂erlang 0 = 1 := by
  have eq (t : ℝ) : (density 0 t).toReal • t = (Ioi 0).indicator (fun t => mass t 1) t := by
    by_cases ht : 0<t
    · simp [density,ht,mass,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
    · simp [density,ht]
  have pos (t : ℝ) : density 0 t < ⊤ := by by_cases ht : 0<t <;> simp [density,ht]
  have ig : IntegrableOn (fun t : ℝ => mass t 1) (Ioi 0) := by simpa using slot_integrable (k:=1) zero_lt_one 1
  constructor
  · rw [erlang,integrable_withDensity_iff_integrable_smul₀' (measurable_density _).aemeasurable (.of_forall pos)]
    simp_rw [eq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr ig
  · rw [erlang,integral_withDensity_eq_integral_toReal_smul (measurable_density _) (.of_forall pos)]
    simp_rw [eq]
    rw [integral_indicator measurableSet_Ioi]
    simpa using slot_integral (k:=1) zero_lt_one 1

end
end DistinctCycleLengths.Mesh.Cutoff
