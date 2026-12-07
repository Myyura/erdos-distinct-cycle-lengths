module
public import DistinctCycleLengths.V2CompletionAllocation
import Mathlib.MeasureTheory.Integral.Prod

/-! The gain from replacing short theta graphs by long chain rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Finset MetricFamily MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

def familyProfit {ι : Type*} [Fintype ι] (F : MetricFamily ι) :=
  2*F.integratedRank - F.integratedCost

def theta (ν : Measure ℝ) := chainFamily (fun _ : Unit => 1) (fun _ => thetaLaw ν)

theorem theta_profit (ν : Measure ℝ) :
    familyProfit (theta ν) = 4/3 * ν.real univ - (∫ x, x ∂ν)/2 := by
  unfold familyProfit theta
  rw [chainFamily_profit, Fintype.sum_unique]
  have hm : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  have hfun : Measurable (fun p : ℝ × ℝ => p.2 + (1:ℝ)*p.1/2) := by fun_prop
  simp only [thetaLaw, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    Measure.map_apply hm MeasurableSet.univ, preimage_univ, Nat.cast_one, integral_smul_measure,
    integral_map hm.aemeasurable hfun.aestronglyMeasurable]
  have eqn (x : ℝ) : x + 1*x/2 = (3/2:ℝ)*x := by ring
  simp_rw [eqn]
  rw [integral_const_mul]
  norm_num
  ring

theorem theta_scaled_profit (c : ℝ≥0∞) (P : Measure ℝ) [IsProbabilityMeasure P] :
    familyProfit (theta (c • P)) = c.toReal * (4/3 - (∫ x, x ∂P)/2) := by
  rw [theta_profit, measureReal_def, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, integral_smul_measure, smul_eq_mul]
  ring

private theorem product_cost (j : ℕ) (P ν : Measure ℝ) [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (hP : Integrable id P) (hν : Integrable id ν) :
    (∫ p, p.2 + (j : ℝ)*p.1/2 ∂P.prod ν) =
      (∫ t, t ∂ν) + (j:ℝ)/2*ν.real univ*(∫ x, x ∂P) := by
  have h₁ : Integrable (fun p : ℝ × ℝ => p.2) (P.prod ν) := hν.comp_snd P
  have h₂ : Integrable (fun p : ℝ × ℝ => (j:ℝ)*p.1/2) (P.prod ν) :=
    ((hP.comp_fst ν).const_mul (j:ℝ)).div_const 2
  rw [integral_add h₁ h₂, integral_div, integral_const_mul,
    integral_fun_snd (μ := P) (ν := ν) (fun x : ℝ => x),
    integral_fun_fst (μ := P) (ν := ν) (fun x : ℝ => x)]
  simp [smul_eq_mul]
  ring

theorem long_profit {ι} [Fintype ι] (j : ι → ℕ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (hP : Integrable id P) (hν : ∀ i, Integrable id (ν i)) :
    familyProfit (chainFamily j (fun i => longLaw (j i) P (ν i))) =
      ∑ i, (longIntensity (j i)).toReal *
        ((2*((j i:ℝ)+1) - (j i:ℝ)/2*(∫ x, x ∂P))*(ν i).real univ - ∫ t, t ∂ν i) := by
  unfold familyProfit
  rw [chainFamily_profit]
  apply sum_congr rfl
  intro i _
  have mass : (P.prod (ν i)) Set.univ = ν i Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, show P Set.univ = 1 from measure_univ, one_mul]
  rw [longLaw, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    mass, integral_smul_measure, smul_eq_mul,
    product_cost _ _ _ hP (hν i)]
  simp only [measureReal_def]
  ring

theorem demand_real {ι} [Fintype ι] (j : ι → ℕ) (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] :
    (demand j ν).toReal = ∑ i, (j i : ℝ)*(longIntensity (j i)).toReal*(ν i).real univ := by
  unfold demand
  rw [ENNReal.toReal_sum (fun i _ => by unfold longIntensity; finiteness)]
  simp [measureReal_def]

/-- The change in profit, relative to filling the short reservoir with
theta graphs alone, is the paper's integral of D over the long bins. -/
theorem allocated_profit {ι} [Fintype ι] (j : ι → ℕ) (K : Measure ℝ) [IsFiniteMeasure K]
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (enough : demand j ν ≤ K univ)
    (hP : Integrable id (reservoirLaw K)) (hν : ∀ i, Integrable id (ν i)) :
    familyProfit (chainFamily j (fun i => longLaw (j i) (reservoirLaw K) (ν i))) +
      familyProfit (theta ((K univ - demand j ν) • reservoirLaw K)) =
      familyProfit (theta K) +
        ∑ i, ∫ t, (longIntensity (j i)).toReal * (2 + 2*(j i:ℝ)/3 - t) ∂ν i := by
  have base := theta_scaled_profit (K univ) (reservoirLaw K)
  rw [reservoir_mass] at base
  rw [long_profit _ _ _ hP hν, theta_scaled_profit, base, ENNReal.toReal_sub_of_le enough (measure_ne_top K _),
    demand_real]
  rw [sub_mul, sum_mul]
  have diff : ∀ i, (longIntensity (j i)).toReal *
        ((2*((j i:ℝ)+1) - (j i:ℝ)/2*(∫ x, x ∂reservoirLaw K)) * (ν i).real univ - ∫ t, t ∂ν i)
        - ((j i:ℝ)*(longIntensity (j i)).toReal*(ν i).real univ)
          * (4/3-(∫ x, x ∂reservoirLaw K)/2)
        = ∫ t, (longIntensity (j i)).toReal * (2 + 2*(j i:ℝ)/3 - t) ∂ν i := by
    intro i
    have hi : Integrable (fun t : ℝ => t) (ν i) := hν i
    rw [integral_const_mul, integral_sub (integrable_const _) hi, integral_const]
    simp only [smul_eq_mul]
    ring
  have all := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl (fun i _ => diff i)
  rw [sum_sub_distrib] at all
  linarith only [all]

end
end DistinctCycleLengths.V2Completion
