module

public import DistinctCycleLengths.ExhaustionFamily

/-! The second-cutoff cost estimate. A block of rank < ak has all cycles
in [0,2ak] once negative profit has been discarded. Its many cycles then
pay for its multiplicity using the single capacity of that interval. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion.Family
open Finset MeasureTheory MetricFamily Mesh
open scoped Classical BigOperators ENNReal
noncomputable section

theorem cycle_interval (F : Family) {b : ℝ} (bp : 0≤b) (cap : F.cycles≤volume)
    (short : ∀ i, ∀ᵐ w ∂F.model.law i,lengthOn univ w ≤ b) :
    ∑ i, (F.count i:ℝ)*(F.model.law i).real Set.univ ≤ b := by
  let closed := Set.Icc (0:ℝ) b
  have prob (i) (C : Finset (Fin (F.model.edges i))) :
      ((F.model.law i).map (lengthOn C)) closed = (F.model.law i) Set.univ := by
    rw [Measure.map_apply (measurable_lengthOn C) measurableSet_Icc]
    apply measure_congr
    filter_upwards [(F.adm i).2.2.1,short i] with w hw fee
    apply propext
    refine ⟨fun _ => trivial,fun _ => ⟨sum_nonneg (fun e _ => (hw e).le),?_⟩⟩
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => (hw e).le)).trans fee
  have mass : F.cycles closed = ∑ i, (F.count i:ℝ≥0∞)*(F.model.law i) Set.univ := by
    unfold cycles MetricFamily.cycleMeasure
    rw [Measure.finsetSum_apply]
    apply sum_congr rfl; intro i _
    rw [Measure.finsetSum_apply]; simp only [prob,sum_const,nsmul_eq_mul,count]
  have bound := cap closed
  rw [mass,Real.volume_Icc,sub_zero] at bound
  have z := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  have finite (i) : (F.model.law i) Set.univ ≠ ⊤ := (F.adm i).1.measure_univ_lt_top.ne
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (by simp) (finite i)),ENNReal.toReal_ofReal bp] at z
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,measureReal_def] using z

theorem small_cost_bound (F : Family) {δ a : ℝ} {k : ℕ} (dp : 0<δ) (ap : 0<a) (kp : 0<k)
    (budget : F.Affordable) (cap : F.cycles ≤ volume)
    (light : ∀ i,(F.blockRank i:ℝ)<a*k) (rich : ∀ i, δ*(k:ℝ)^2 < F.count i) :
    F.cost ≤ 4*a^2/δ := by
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  let b := 2*a*(k:ℝ)
  have bp : 0≤b := by dsimp [b]; positivity
  have short (i) : ∀ᵐ w ∂F.model.law i,lengthOn univ w ≤ b :=
    (budget i).mono fun _ m => m.trans (by dsimp [b]; linarith only [light i])
  have volumeBound := cycle_interval F bp cap short
  let weights := ∑ i,(F.model.law i).real Set.univ
  have countPaid : δ*(k:ℝ)^2*weights ≤ b := by
    apply le_trans _ volumeBound
    simp only [weights,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rich i).le measureReal_nonneg
  have costPaid : F.cost ≤ b*weights := by
    simp only [weights,mul_sum]
    apply sum_le_sum; intro i _
    let := (F.adm i).1
    have pay := integral_mono_ae (F.adm i).2.2.2 (integrable_const b) (short i)
    rw [integral_const,smul_eq_mul,mul_comm] at pay
    exact pay
  have weight : weights ≤ b/(δ*(k:ℝ)^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [countPaid])
  apply costPaid.trans (mul_le_mul_of_nonneg_left weight bp |>.trans_eq ?_)
  dsimp [b]; field_simp; ring

end
end DistinctCycleLengths.Exhaustion.Family
