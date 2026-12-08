module
public import DistinctCycleLengths.CurrentPaper
public import DistinctCycleLengths.PaperCutoffSamples
public import DistinctCycleLengths.PrescribedMesh

/-! Bounded-cost cutoff and the integer mesh scale in the revised paper. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.CurrentPaper
open Filter Mesh Mesh.Cutoff Mesh.Poisson MeasureTheory MetricFamily

/-- A single cutoff constant works for every family of cost at most C².
The output retains its samplewise injection into the original cycles. -/
theorem lemma_3_6 : ∃ c : ℝ, 0 < c ∧
    ∀ {I : Type} (F : MetricFamily I) (adm : F.Admissible)
      (_ : Measure.sum (typeCycles F) ≤ volume) {u : ℝ}
      (_ : HasSum (typeCost F) u) (_ : u ≤ sharpCoefficient^2)
      {k : ℕ} (_ : 2 ≤ k),
      ∃ D : SampleCutoff F k (3*256000), D.Realizes adm ∧
        let H := D.output adm
        H.Admissible ∧ H.cycleMeasure ≤ Measure.sum (typeCycles F) ∧
        (∀ p, isCyclicBlock (H.graph p) = true) ∧ (∀ p, (cycles (H.graph p)).card ≤ k^2) ∧
        2*(∑' i, typeRank F i)-u-c/k ≤ 2*H.integratedRank-H.integratedCost := by
  refine ⟨(24*256000+58)*(sharpCoefficient^2)^((1:ℝ)/4)+1, by positivity, ?_⟩
  intro I F adm cap u cost hu k hk
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨D,realizes,had,hcap,blocks,counts,_,_,profit⟩ :=
    lemma_4_7_samples F adm cap cost hk (show 0 < 1/(k:ℝ) by positivity)
  refine ⟨D,realizes,had,hcap,blocks,counts,?_⟩
  apply le_trans _ profit
  have un : 0 ≤ u := cost.nonneg fun i => by
    exact integral_nonneg_of_ae (by
      filter_upwards [(adm i).2.2.1] with x hx
      exact Finset.sum_nonneg fun e _ => (hx e).le)
  have mono := Real.rpow_le_rpow un hu (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [add_div]
  linarith only [div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left mono (show (0:ℝ) ≤ 24*256000+58 by norm_num)) kp.le]

/-- The matching conclusion with precisely the floored denominator of Lemma 6.1. -/
theorem lemma_4_1 : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    Paper.deficit n ≤ B * Real.sqrt n / (⌊Paper.logScale n⌋₊ : ℝ) := by
  obtain ⟨n₀,_,bound⟩ := DistinctCycleLengths.theorem_1_2.2 1 zero_lt_one
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_ge_atTop n₀,logScale_atTop.eventually_ge_atTop 1] with n hn high
  have hp : 0 < ⌊Paper.logScale n⌋₊ := Nat.floor_pos.mpr high
  exact (bound n hn).trans (div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast hp) (Nat.floor_le (by linarith : 0 ≤ Paper.logScale n)))

end DistinctCycleLengths.CurrentPaper
end
