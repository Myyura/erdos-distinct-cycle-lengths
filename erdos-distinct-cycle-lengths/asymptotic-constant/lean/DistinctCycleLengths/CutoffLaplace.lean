module

public import DistinctCycleLengths.CutoffSampleBound
public import DistinctCycleLengths.MeshRoundedCapacity

/-! Integration of the original-cycle survival bound under unit capacity. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily Poisson Subdivision
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} (G : Edges m n) (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (pos : ∀ᵐ w ∂μ, ∀ e, 0 < w e) {u : ℝ}

include pos

private theorem integrable_survivor (up : 0 ≤ u) (C : Finset (Fin m)) :
    Integrable (fun w => Real.exp (-u*lengthOn C w)) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' ((measurable_const.mul (measurable_lengthOn C)).exp.aestronglyMeasurable)
  filter_upwards [pos] with w wp
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr up) (sum_nonneg fun e _ => (wp e).le))

theorem surviving_integrable (up : 0 ≤ u) : Integrable (fun w => survivingSum G w u) μ :=
  integrable_finsetSum _ fun C _ => integrable_survivor μ pos up C

theorem laplace_bound (up : 0 < u) (cap : ∑ C ∈ cycles G, μ.map (lengthOn C) ≤ volume) :
    ∫ w, survivingSum G w u ∂μ ≤ 1/u := by
  let g := slotTest u 0
  have dom := integral_mono_measure cap (.of_forall (fun t => (test_bounds up.le 0 t).1))
    ((integrable_indicator_iff measurableSet_Ioi).mpr (slot_integrable up 0))
  change (∫ t, g t ∂∑ C ∈ cycles G, μ.map (lengthOn C)) ≤
    ∫ t, (Set.Ioi (0:ℝ)).indicator (fun t => Poisson.mass (u*t) 0) t at dom
  rw [integral_finsetSum_measure (fun C _ => integrable_test up.le 0 (μ.map (lengthOn C))),
    integral_indicator measurableSet_Ioi,slot_integral up] at dom
  apply le_trans _ dom
  change (∫ w, ∑ C ∈ cycles G,Real.exp (-u*lengthOn C w) ∂μ) ≤ _
  rw [integral_finsetSum (cycles G) (fun C _ => integrable_survivor μ pos up.le C)]
  apply le_of_eq
  apply sum_congr rfl
  intro C hc
  rw [integral_map (measurable_lengthOn C).aemeasurable (measurable_test _ _).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [pos] with w wp
  have ht : 0 < lengthOn C w := sum_pos (fun e _ => wp e) ((mem_cycles_iff G C).mp hc).1.1
  simp [slotTest,ht,Poisson.mass,neg_mul]

theorem proxy_integrable (k i : ℕ) {dt : ℝ} (dp : 0 ≤ dt) (cost : Integrable (lengthOn univ) μ) :
    Integrable (fun w => costProxy G k w dt i) μ := by
  unfold costProxy
  split
  · exact cost
  · exact (surviving_integrable G μ pos (mul_nonneg (Nat.cast_nonneg _) dp)).const_mul _

end
end DistinctCycleLengths.Mesh.Cutoff
