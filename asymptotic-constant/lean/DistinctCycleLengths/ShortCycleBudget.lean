module
public import DistinctCycleLengths.MetricFamilies

/-! The small-cost estimate in the exhaustion step. If every block fits
in a short interval, the cycle capacity of that interval bounds its mass,
counting all cycles of each block with multiplicity. -/
@[expose] public section
namespace DistinctCycleLengths.MetricFamily
open MeasureTheory Finset
open scoped ENNReal Classical
variable {I : Type*} [Fintype I] (F : MetricFamily I)

theorem short_interval_budget (h : F.Admissible) (cap : F.cycleMeasure ≤ volume) {B : ℝ}
    (B0 : 0≤B) (short : ∀ i, ∀ᵐ w ∂F.law i, lengthOn univ w ≤ B) :
    (∑ i, ((Mesh.cycles (F.graph i)).card : ℝ)*(F.law i).real Set.univ) ≤ B := by
  let J := Set.Icc 0 B
  have all (i) (c : Finset (Fin (F.edges i))) : (F.law i).map (lengthOn c) J = (F.law i) Set.univ := by
    rw [Measure.map_apply (measurable_lengthOn c) measurableSet_Icc]
    apply measure_congr
    filter_upwards [(h i).2.2.1,short i] with w pos len
    apply propext
    change (0 ≤ ∑ e ∈ c, w e ∧ ∑ e ∈ c,w e ≤ B) ↔ True
    exact iff_true_intro ⟨sum_nonneg (fun e _ => (pos e).le),
      (sum_le_univ_sum_of_nonneg fun e => (pos e).le).trans len⟩
  have occupied : F.cycleMeasure J = ∑ i, (Mesh.cycles (F.graph i)).card • (F.law i) Set.univ := by
    unfold cycleMeasure
    simp only [Measure.finsetSum_apply,all,sum_const]
  have upper := cap J
  rw [occupied,Real.volume_Icc,sub_zero] at upper
  have finite (i) : (F.law i) Set.univ ≠ ⊤ := by let := (h i).1; exact measure_ne_top _ _
  have b := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  simp only [nsmul_eq_mul] at b
  have ff (i : I) : ((Mesh.cycles (F.graph i)).card : ℝ≥0∞) * (F.law i) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (finite i)
  rw [ENNReal.toReal_sum (fun i _ => ff i)] at b
  simpa only [
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal B0,measureReal_def] using b

theorem cost_of_many_short_cycles (h : F.Admissible) (cap : F.cycleMeasure ≤ volume) {B Q : ℝ}
    (bp : 0≤B) (qp : 0<Q) (short : ∀ i, ∀ᵐ w ∂F.law i, lengthOn univ w ≤ B)
    (many : ∀ i, Q ≤ ((Mesh.cycles (F.graph i)).card:ℝ)) :
    F.integratedCost ≤ B^2/Q := by
  have charge := short_interval_budget F h cap bp short
  have counted : Q * (∑ i, (F.law i).real Set.univ) ≤ B := by
    rw [mul_sum]
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (many i) measureReal_nonneg).trans charge
  have cost : F.integratedCost ≤ B*(∑ i,(F.law i).real Set.univ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    let := (h i).1
    have bound := integral_mono_ae (h i).2.2.2 (integrable_const B) (short i)
    simpa only [integral_const,smul_eq_mul,mul_comm] using bound
  apply (le_div_iff₀ qp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cost qp.le,mul_le_mul_of_nonneg_left counted bp]

/-- Blocks with b < a k, W ≤ 2b and q > δk² have cost at most 4a²/δ.
The bound is independent of the integer scale k. -/
theorem exhaustion_small_cost (h : F.Admissible) (cap : F.cycleMeasure ≤ volume) {a δ : ℝ}
    (ap : 0<a) (dp : 0<δ) {k : ℕ} (kp : 0<k)
    (rank : ∀ i, ((F.edges i+1-F.vertices i:ℕ):ℝ) < a*k)
    (length : ∀ i, ∀ᵐ w ∂F.law i, lengthOn univ w ≤ 2*((F.edges i+1-F.vertices i:ℕ):ℝ))
    (many : ∀ i, δ*(k:ℝ)^2 < ((Mesh.cycles (F.graph i)).card:ℝ)) :
    F.integratedCost ≤ 4*a^2/δ := by
  have q := cost_of_many_short_cycles F h cap (B:=2*a*k) (Q:=δ*(k:ℝ)^2) (by positivity) (by positivity)
    (fun i => (length i).mono (fun _ h => by linarith only [rank i,h])) (fun i => (many i).le)
  convert q using 1
  field_simp
  ring

end DistinctCycleLengths.MetricFamily
