module

public import DistinctCycleLengths.TreeBound
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The tree-price integral in Theorem 1.4

All integrals use Lebesgue measure on the real line. The change of variables
uses the parameter `u = s+1` so that the exponential integral begins at two. -/

public section

namespace DistinctCycleLengths.TreeBound

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable def treeIntegralConstant : ℝ := 2 + 2 * Real.exp 2 * ∫ u : ℝ in Ioi 2, Real.exp (-u)/u

private theorem expLimit : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

private theorem kernelIntegrable : IntegrableOn (fun u : ℝ => Real.exp (-u)/u) (Ioi 2) := by
  have hExp : IntegrableOn (fun u : ℝ => -Real.exp (-u)) (Ioi 2) := by
    apply integrableOn_Ioi_deriv_of_nonpos' (g := fun u : ℝ => Real.exp (-u)) _ _ expLimit
    · intro u _
      simpa using (hasDerivAt_id' u).neg.exp
    · intro u _; exact neg_nonpos.mpr (Real.exp_pos _).le
  have hm : Measurable (fun u : ℝ => Real.exp (-u)/u) := by fun_prop
  apply hExp.neg.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2:ℝ)))] with u hu
  have hu' : 2 < u := hu
  simp only [Pi.neg_apply, neg_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    (Real.exp_pos _).le (by linarith : 0 ≤ u))]
  exact div_le_self (Real.exp_pos _).le (by linarith)

theorem treeIntegralConstant_lt : treeIntegralConstant < 4095/1504 := by
  let f := fun u : ℝ => Real.exp (-u)/u
  let F := fun x : ℝ => Real.exp 2 * ∫ u in (2:ℝ)..(x+2), f u
  have hF (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F (Real.exp (-x)/(x+2)) x := by
    have hix : IntervalIntegrable f volume 2 (x+2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
        (kernelIntegrable.mono_set Ioc_subset_Ioi_self)
    have hm : Measurable f := by dsimp [f]; fun_prop
    have hc : ContinuousAt f (x+2) := by dsimp [f]; fun_prop (disch := linarith)
    have hprim := intervalIntegral.integral_hasDerivAt_right hix
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hc
    have hcomp := ((hprim.comp x ((hasDerivAt_id' x).add_const 2)).const_mul (Real.exp 2))
    convert hcomp using 1
    · rfl
    change Real.exp (-x) / (x + 2) = Real.exp 2 * (f (x+2) * 1)
    rw [mul_one]
    dsimp [f]
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2; ring
  have ht : Tendsto (fun x : ℝ => x+2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hlim := (intervalIntegral_tendsto_integral_Ioi 2 kernelIntegrable ht).const_mul (Real.exp 2)
  have h := improperIntegralBound F (by simp [F]) hF hlim
  dsimp [treeIntegralConstant]
  linarith [h.2.1]

private noncomputable def timeParam (u : ℝ) : ℝ := 2 * (u-1)^2/u
private noncomputable def speed (u : ℝ) : ℝ := 2 - 2/u^2

private theorem timeParam_deriv {u : ℝ} (hu : 2 ≤ u) : HasDerivAt timeParam (speed u) u := by
  have h0 : u ≠ 0 := by linarith
  have h := ((((hasDerivAt_id' u).sub_const 1).fun_pow 2).const_mul 2).fun_div (hasDerivAt_id' u) h0
  convert h using 1
  · rfl
  dsimp [speed]
  field_simp; ring

private theorem speed_pos {u : ℝ} (hu : 2 ≤ u) : 0 < speed u := by
  have hu' : 0 < u^2 := by positivity
  dsimp [speed]; rw [sub_pos, div_lt_iff₀ hu']; nlinarith [sq_nonneg (u-2)]

private theorem paramStrict : StrictMonoOn timeParam (Ioi 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 2)
  · intro u hu
    exact (timeParam_deriv (le_of_lt hu)).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : 2 < u := interior_subset hu
    rw [(timeParam_deriv hu'.le).deriv]
    exact speed_pos hu'.le

private theorem paramImage : timeParam '' Ioi 2 = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : 2 < u := hu
    change 1 < 2*(u-1)^2/u
    rw [lt_div_iff₀ (by linarith : 0 < u)]
    nlinarith [mul_pos (show 0 < 2*u-1 by linarith) (show 0 < u-2 by linarith)]
  · intro ht
    have ht' : 1 < t := ht
    obtain ⟨a, ha, he⟩ := treePrice_tail_covers ht'.le
    have ha' : 1 < a := by
      rcases ha.eq_or_lt with h | h
      · rw [← h] at he; norm_num at he; linarith
      · exact h
    exact ⟨a+1, show 2 < a+1 by linarith, by simpa [timeParam] using he⟩

private noncomputable def correction (u : ℝ) : ℝ := Real.exp (-u) * (-2/u+2/u^2)
private noncomputable def correctionSlope (u : ℝ) : ℝ := Real.exp (-u) * (2/u-4/u^3)

private theorem correction_deriv {u : ℝ} (hu : 2 ≤ u) :
    HasDerivAt correction (correctionSlope u) u := by
  have h0 : u ≠ 0 := by linarith
  have h1 := (hasDerivAt_const u (-2:ℝ)).fun_div (hasDerivAt_id' u) h0
  have h2 := (hasDerivAt_const u (2:ℝ)).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero _ h0)
  have h := (hasDerivAt_id' u).neg.exp.fun_mul (h1.fun_add h2)
  convert h using 1
  · rfl
  · dsimp [correctionSlope]
    field_simp [h0]
    ring

private theorem correction_nonneg {u : ℝ} (hu : 2 < u) : 0 ≤ correctionSlope u := by
  have h : 0 < u := by linarith
  apply mul_nonneg (Real.exp_pos _).le
  apply sub_nonneg.mpr
  rw [div_le_div_iff₀ (pow_pos h _) h]
  nlinarith [mul_nonneg h.le (show 0 ≤ u^2-2 by nlinarith [sq_nonneg (u-2)])]

private theorem correction_limit : Tendsto correction atTop (𝓝 0) := by
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have H := expLimit.mul (((hinv.const_mul (-2)).add ((hinv.pow 2).const_mul 2)))
  unfold correction
  simpa [div_eq_mul_inv] using H

private theorem transformed (u : ℝ) (hu : 2 < u) :
    |speed u| • treePrice (timeParam u) =
      Real.exp 2 * (2 * (Real.exp (-u)/u) + correctionSlope u) := by
  have h0 : u ≠ 0 := by linarith
  have h := treePrice_tail (a := u-1) (by linarith)
  simp only [sub_add_cancel] at h
  change |speed u| * treePrice (2*(u-1)^2/u) = _
  rw [h, abs_of_pos (speed_pos hu.le), show 1-(u-1) = 2 + -u by ring, Real.exp_add]
  dsimp [speed, correctionSlope]
  ring

theorem treePrice_measurable : Measurable treePrice := treePrice_antitone.measurable

theorem treePrice_integrable_and_integral : IntegrableOn treePrice (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, treePrice t) = treeIntegralConstant := by
  let K := fun u : ℝ => Real.exp (-u)/u
  have hK : IntegrableOn K (Ioi 2) := kernelIntegrable
  have hD := integrableOn_Ioi_deriv_of_nonneg' (a := (2:ℝ)) (fun _ hx => correction_deriv hx)
    (fun _ hx => correction_nonneg hx) correction_limit
  have hDI := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (2:ℝ)) (fun _ hx => correction_deriv hx)
    (fun _ hx => correction_nonneg hx) correction_limit
  have hInt : IntegrableOn (fun u => |speed u| • treePrice (timeParam u)) (Ioi 2) := by
    apply Integrable.congr (((hK.const_mul (2:ℝ)).add hD).const_mul (Real.exp 2))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2:ℝ)))] with u hu
    exact (transformed u hu).symm
  have derivOn := fun (x : ℝ) (hx : x ∈ Ioi (2:ℝ)) =>
    (timeParam_deriv (le_of_lt hx)).hasDerivWithinAt (s := Ioi (2:ℝ))
  have htail := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    derivOn paramStrict.injOn treePrice).2 hInt
  rw [paramImage] at htail
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    derivOn paramStrict.injOn treePrice
  rw [paramImage] at hchange
  have hTailInt : (∫ x : ℝ in Ioi 1, treePrice x) =
      Real.exp 2 * (2 * (∫ u : ℝ in Ioi 2, K u) + -correction 2) := by
    rw [hchange]
    calc
      _ = ∫ u : ℝ in Ioi 2, Real.exp 2 * (2 * K u + correctionSlope u) :=
        setIntegral_congr_fun measurableSet_Ioi (fun u hu => transformed u hu)
      _ = _ := by
        rw [integral_const_mul, integral_add (hK.const_mul _) hD, integral_const_mul, hDI, zero_sub]
  have heq : Set.EqOn treePrice (fun t : ℝ => 2-t) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact fun _ hx => treePrice_short hx.2
  have hlinear : Continuous (fun t : ℝ => 2 - t) := by fun_prop
  have hhead := (hlinear.intervalIntegrable 0 1 (μ := volume)).congr
    (fun x hx => heq (Set.uIoc_subset_uIcc hx) |>.symm)
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num)]
    exact (hhead.1).union htail
  have htotal := intervalIntegral.integral_interval_add_Ioi' hhead htail
  have headValue : (∫ x : ℝ in 0..1, treePrice x) = 3/2 := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_sub (f := fun _ : ℝ => 2) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  rw [headValue, hTailInt] at htotal
  rw [← htotal]
  dsimp [K, treeIntegralConstant, correction]
  rw [Real.exp_neg]
  field_simp [(Real.exp_pos 2).ne']
  ring

theorem treePrice_integral : (∫ t : ℝ in Ioi 0, treePrice t) = treeIntegralConstant :=
  treePrice_integrable_and_integral.2

end DistinctCycleLengths.TreeBound
