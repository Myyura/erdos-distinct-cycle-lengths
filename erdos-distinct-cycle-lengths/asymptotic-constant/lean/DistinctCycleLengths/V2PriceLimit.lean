module
public import DistinctCycleLengths.V2Packing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Recover a pointwise Borel price from a Lipschitz primitive. On the
exceptional null set of nondifferentiability we pay the full value two.
Common right dilations suffice, since their excess cost tends to zero. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open MeasureTheory Set Filter Finset MetricFamily
open scoped Topology Classical

noncomputable section

def primitivePrice (F : ℝ → ℝ) : ℝ → ℝ :=
  {t | DifferentiableAt ℝ F t}.piecewise (deriv F) (fun _ => 2)

private theorem price_ae {F : ℝ → ℝ} (lip : LipschitzWith 2 F) :
    primitivePrice F =ᵐ[volume] deriv F := by
  filter_upwards [lip.ae_differentiableAt_real] with t ht
  exact Set.piecewise_eq_of_mem (hi := ht) ..

theorem primitivePrice_bounds {F : ℝ → ℝ} (lip : LipschitzWith 2 F) (mono : Monotone F) :
    Measurable (primitivePrice F) ∧ ∀ t, 0 ≤ primitivePrice F t ∧ primitivePrice F t ≤ 2 := by
  refine ⟨(measurable_deriv F).piecewise (measurableSet_of_differentiableAt ℝ F) measurable_const, ?_⟩
  intro t
  by_cases h : DifferentiableAt ℝ F t
  · have hu := norm_deriv_le_of_lipschitz (x₀ := t) lip
    simp only [primitivePrice, Set.piecewise, Set.mem_ofPred_eq, ite_eq_left h]
    exact ⟨mono.deriv_nonneg, (le_abs_self _).trans hu⟩
  · simp [primitivePrice, Set.piecewise, h]

theorem primitivePrice_area {F : ℝ → ℝ} {P : ℝ} (lip : LipschitzWith 2 F) (mono : Monotone F)
    (zero : F 0 = 0) (bounded : ∀ t, F t ≤ P) :
    IntegrableOn (primitivePrice F) (Ioi 0) ∧ (∫ t in Ioi 0, primitivePrice F t) ≤ P := by
  have ac (n : ℕ) : AbsolutelyContinuousOnInterval F 0 (n : ℝ) :=
    lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have int (n : ℕ) : (∫ t in (0:ℝ)..(n:ℝ), deriv F t) = F n := by
    rw [(ac n).integral_deriv_eq_sub,zero,sub_zero]
  have i : IntegrableOn (deriv F) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded P 0
      (fun n : ℕ => (ac n).intervalIntegrable_deriv.1) tendsto_natCast_atTop_atTop
    filter_upwards with n
    simp only [Real.norm_eq_abs, abs_of_nonneg mono.deriv_nonneg, int, bounded]
  have h := le_of_tendsto' (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_natCast_atTop_atTop)
    (fun n : ℕ => (int n).symm ▸ bounded n)
  have ae : primitivePrice F =ᵐ[volume.restrict (Ioi 0)] deriv F := ae_restrict_of_ae (μ := volume) (s := Ioi 0) (price_ae lip)
  exact ⟨i.congr ae.symm, (integral_congr_ae ae).le.trans h⟩

def rightCharge (F : ℝ → ℝ) (d t : ℝ) := (F (t+d*t)-F t)/(d*t)

/-- This limit preserves graph constraints at every positive edge vector,
even when a cycle length belongs to the exceptional null set. -/
theorem primitivePrice_covers {F : ℝ → ℝ} (lip : LipschitzWith 2 F)
    {m n : ℕ} (G : Mesh.Edges m n) (x : Fin m → ℝ) (hx : ∀ e, 0 < x e)
    (covers : ∀ d : ℝ, 0 < d →
      2*((m+1-n:ℕ):ℝ) - (1+d)*lengthOn univ x ≤
        ∑ c ∈ Mesh.cycles G, rightCharge F d (lengthOn c x)) :
    2*((m+1-n:ℕ):ℝ)-lengthOn univ x ≤ ∑ c ∈ Mesh.cycles G, primitivePrice F (lengthOn c x) := by
  let U (d t : ℝ) := if DifferentiableAt ℝ F t then rightCharge F d t else 2
  have bound (d t : ℝ) (hd : 0 < d) (ht : 0 < t) : rightCharge F d t ≤ U d t := by
    by_cases hf : DifferentiableAt ℝ F t
    · simp [U,hf]
    · simp only [U,ite_eq_right hf,rightCharge,div_le_iff₀ (mul_pos hd ht)]
      have h := lip.dist_le_mul (t+d*t) t
      simp only [Real.dist_eq,add_sub_cancel_left,NNReal.coe_ofNat,abs_of_pos (mul_pos hd ht)] at h
      exact (le_abs_self _).trans h
  have tend (t : ℝ) (ht : 0 < t) : Tendsto (fun d => U d t) (𝓝[>] 0) (𝓝 (primitivePrice F t)) := by
    by_cases hf : DifferentiableAt ℝ F t
    · simp only [U,hf,ite_true,primitivePrice,Set.piecewise,Set.mem_ofPred_eq]
      have hdt : Tendsto (fun d : ℝ => d*t) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
            (continuous_id.mul continuous_const).continuousAt :
              Tendsto (fun d : ℝ => d*t) (𝓝[>] 0) (𝓝 (0*t)))
        · filter_upwards [self_mem_nhdsWithin] with d hd
          exact mul_pos hd ht
      simpa only [rightCharge,Function.comp_def,smul_eq_mul,div_eq_inv_mul] using
        hf.hasDerivAt.tendsto_slope_zero_right.comp hdt
    · simp [U,hf,primitivePrice,Set.piecewise]
  have pos (c) (hc : c ∈ Mesh.cycles G) : 0 < lengthOn c x :=
    sum_pos (fun e _ => hx e) ((Mesh.Subdivision.mem_cycles_iff G c).mp hc).1.1
  have lhs : Tendsto (fun d : ℝ => 2*((m+1-n:ℕ):ℝ)-(1+d)*lengthOn univ x)
      (𝓝[>] 0) (𝓝 (2*((m+1-n:ℕ):ℝ)-lengthOn univ x)) := by
    have h : Continuous (fun d : ℝ => 2*((m+1-n:ℕ):ℝ)-(1+d)*lengthOn univ x) := by fun_prop
    simpa using h.continuousAt.continuousWithinAt.tendsto (s := Ioi 0) (x := 0)
  apply le_of_tendsto_of_tendsto lhs (tendsto_finsetSum _ (fun c hc => tend _ (pos c hc)))
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (covers d hd).trans (sum_le_sum fun c hc => bound _ _ hd (pos c hc))

end
end DistinctCycleLengths.V2
