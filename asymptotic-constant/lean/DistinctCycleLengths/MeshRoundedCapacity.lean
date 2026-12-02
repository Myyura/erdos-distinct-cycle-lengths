module

public import DistinctCycleLengths.MeshRoundedLaw

/-! Passing the one-cycle Poisson probabilities through the cycle
measure domination of a metric family. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Poisson
open Finset MeasureTheory MetricFamily Set Subdivision
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [Fintype ι] (F : MetricFamily ι)

def slotTest (k : ℝ) (j : ℕ) := (Ioi (0:ℝ)).indicator (fun t => mass (k*t) j)

private theorem measurable_test (k : ℝ) (j : ℕ) : Measurable (slotTest k j) := by
  apply Measurable.indicator _ measurableSet_Ioi
  unfold mass; fun_prop

private theorem test_bounds {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (t : ℝ) :
    0 ≤ slotTest k j t ∧ slotTest k j t ≤ 1 := by
  by_cases ht : 0 < t
  · have hp := mul_nonneg hk ht.le
    simp only [slotTest,indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht)]
    refine ⟨mass_nonneg hp _,?_⟩
    simpa using sum_le_hasSum ({j} : Finset ℕ) (fun q _ => mass_nonneg hp q) (mass_hasSum (k*t))
  · simp [slotTest,ht]

private theorem integrable_test {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (slotTest k j) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (measurable_test _ _).aestronglyMeasurable
  exact .of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (test_bounds hk j t).1]; exact (test_bounds hk j t).2

theorem family_slot (h : F.Admissible) (cap : F.cycleMeasure ≤ volume) {k : ℕ} (hk : 0 < k)
    (j : ℕ) (hj : j ≤ 4*k^2) :
    (∑ i, ∑ a : samples k (F.edges i), weight (F.law i) a *
      EarCount.roundedSlot (F.graph i) (fun e => (a e).val) j) ≤ 1/(k:ℝ) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let g := slotTest (k:ℝ) j
  have dom := integral_mono_measure cap (.of_forall (fun t => (test_bounds kp.le j t).1))
    ((integrable_indicator_iff measurableSet_Ioi).mpr (slot_integrable kp j))
  have massEq (i) : (∑ a : samples k (F.edges i), weight (F.law i) a *
      EarCount.roundedSlot (F.graph i) (fun e => (a e).val) j) =
      ∑ C ∈ cycles (F.graph i), ∫ t, g t ∂(F.law i).map (lengthOn C) := by
    obtain ⟨finite,-,pos,-⟩ := h i
    let := finite
    have ig (C : Finset (Fin (F.edges i))) : Integrable (g ∘ lengthOn C) (F.law i) :=
      (integrable_map_measure (measurable_test _ _).aestronglyMeasurable (measurable_lengthOn C).aemeasurable).mp
        (integrable_test kp.le j _)
    rw [weighted_slot _ _ _ hj _ pos]
    have repl (C : Finset (Fin (F.edges i))) : (∫ t, g t ∂(F.law i).map (lengthOn C)) =
        ∫ l, (g ∘ lengthOn C) l ∂F.law i :=
      integral_map (measurable_lengthOn C).aemeasurable (measurable_test _ _).aestronglyMeasurable
    simp_rw [repl]
    rw [← integral_finsetSum _ (fun C _ => ig C)]
    apply integral_congr_ae
    filter_upwards [pos] with l hl
    apply sum_congr rfl
    intro C hc
    have nonempty := ((mem_cycles_iff (F.graph i) C).mp hc).1.1
    have ht : 0 < lengthOn C l := sum_pos (fun e _ => hl e) nonempty
    simp [Function.comp,g,slotTest,ht]
  have it (i) (C : Finset (Fin (F.edges i))) : Integrable g ((F.law i).map (lengthOn C)) := by
    let := (h i).1
    exact integrable_test kp.le _ _
  have componentInt (i) : Integrable g (∑ C ∈ cycles (F.graph i), (F.law i).map (lengthOn C)) :=
    integrable_finsetSum_measure.mpr fun C _ => it i C
  have all : ∫ t, g t ∂F.cycleMeasure = ∑ i, ∑ C ∈ cycles (F.graph i), ∫ t, g t ∂(F.law i).map (lengthOn C) := by
    rw [MetricFamily.cycleMeasure,integral_finsetSum_measure (fun i _ => componentInt i)]
    exact sum_congr rfl fun i _ => integral_finsetSum_measure (fun C _ => it i C)
  change (∫ t, g t ∂F.cycleMeasure) ≤ ∫ t, (Ioi (0:ℝ)).indicator (fun t => mass (k*t) j) t at dom
  rw [all,integral_indicator measurableSet_Ioi,slot_integral kp] at dom
  simpa only [massEq] using dom

end
end DistinctCycleLengths.Mesh.Poisson
