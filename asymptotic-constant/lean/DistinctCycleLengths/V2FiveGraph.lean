module
public import DistinctCycleLengths.NumericalTheorem
import all DistinctCycleLengths.Certificate
import all DistinctCycleLengths.CertificateDensity
import all DistinctCycleLengths.CertificateFamily

/-! The nine-row packing in Section 6. We use the certified graph templates and
their enumerated cycle measures from version 1. The coordinate changes below
convert its integer row representation to the units in the new table. -/
@[expose] public section
namespace DistinctCycleLengths.V2FiveGraph
open DistinctCycleLengths.Certificate Finset MeasureTheory Set
open scoped ENNReal Classical
open Shape

/-- Each row stores the printed graph, 2000u, 2000v, and 3447w.
The common denominator of the weights is 3447 = 9 * 383. -/
def table : List Row := [
  ⟨triangle, 0, 1300, 3447⟩, ⟨dipole, 975, 1350, 4 * 383⟩,
  ⟨tetrahedron, 1200, 1600, 143 * 9⟩, ⟨cube, 1440, 1530, 46 * 9⟩,
  ⟨cube, 1530, 1600, 23 * 9⟩, ⟨cube, 1600, 1836, 16 * 9⟩,
  ⟨petersen, 1275, 1350, 14 * 9⟩, ⟨petersen, 1350, 1600, 18 * 9⟩,
  ⟨petersen, 1600, 1800, 51 * 9⟩]

private theorem ordered (r : Row) (hr : r ∈ table) : r.left ≤ r.right := by
  have h : table.all (fun t => decide (t.left ≤ t.right)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

def tableBands : List Band := table.flatMap fun r => (spectrum r.graph).map r.band

set_option maxRecDepth 4000 in
private theorem checked_starts : tableBands.all
    (fun b => decide (height b.lo tableBands ≤ 3447 * 720)) = true := by decide

/-- Every real length belongs to a cell in this integer sweep.
Cell heights are measured in units of 1/(3447 * 720). -/
theorem capacity_cells (x : ℕ) : height x tableBands ≤ 3447 * 720 := by
  apply capacity_from_starts _ _ (by decide) _ x
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp checked_starts b hb)

noncomputable section

def raw : MetricFamily (Fin table.length) where
  edges i := table[i].graph.edges.length
  vertices i := table[i].graph.order
  graph i := labelled table[i].graph
  law i := table[i].law

def scaleMass {ι : Type} (F : MetricFamily ι) (c : ℝ) : MetricFamily ι :=
  { F with law := fun i => ENNReal.ofReal c • F.law i }

private theorem scaleMass_cycles {ι : Type} [Fintype ι] (F : MetricFamily ι) (c : ℝ) :
    (scaleMass F c).cycleMeasure = ENNReal.ofReal c • F.cycleMeasure := by
  unfold MetricFamily.cycleMeasure scaleMass
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_sum]
  apply sum_congr rfl
  intro t _
  exact Measure.map_smul _ (MetricFamily.measurable_lengthOn t).aemeasurable

private theorem scaleMass_rank {ι : Type} [Fintype ι] (F : MetricFamily ι) {c : ℝ} (hc : 0 ≤ c) :
    (scaleMass F c).integratedRank = c * F.integratedRank := by
  unfold MetricFamily.integratedRank scaleMass
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc]
  ring

private theorem scaleMass_cost {ι : Type} [Fintype ι] (F : MetricFamily ι) {c : ℝ} (hc : 0 ≤ c) :
    (scaleMass F c).integratedCost = c * F.integratedCost := by
  unfold MetricFamily.integratedCost scaleMass
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

private theorem cancel_bound (μ : Measure ℝ) (h : μ ≤ ENNReal.ofReal (3447/10000 : ℝ) • volume) :
    ENNReal.ofReal (10000/3447 : ℝ) • μ ≤ volume := by
  calc
    _ ≤ ENNReal.ofReal (10000/3447 : ℝ) • (ENNReal.ofReal (3447/10000 : ℝ) • volume) :=
      fun t => mul_le_mul_right (h t) _
    _ = _ := by rw [smul_smul, ← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- The old representation uses endpoints in units of 1/80 and weights in
units of 1/10000. Correct the density, then dilate the lengths and mass
by 80/2000 to obtain exactly the nine row laws of the paper. -/
def weighted : MetricFamily (Fin table.length) :=
  scaleMass raw (10000 / 3447)

def packing : MetricFamily (Fin table.length) := weighted.dilate (1/25)

private theorem row_order (r : Row) (hr : r ∈ table) : r.u ≤ r.v := by
  unfold Row.u Row.v
  gcongr
  exact_mod_cast ordered r hr

set_option backward.isDefEq.respectTransparency false in
private theorem raw_admissible : raw.Admissible := by
  intro i
  let r := table[i]
  let := interval_finite r
  let := Measure.isFiniteMeasure_map r.intervalLaw r.metric
  change IsFiniteMeasure r.law ∧ _ ∧ (∀ᵐ x ∂r.law, ∀ e, 0 < x e) ∧ Integrable (MetricFamily.lengthOn univ) r.law
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top,template_connected _,?_,?_⟩
  · apply Measure.ae_smul_measure
    apply (ae_map_iff (measurable_metric r).aemeasurable ?_).mpr
    · have near := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := r.u) (b := r.v))
      have nz := ((volume : Measure ℝ).restrict (Ico r.u r.v)).ae_ne 0
      filter_upwards [near, nz] with z hz hn e
      have hu : 0 ≤ r.u := by unfold Row.u; positivity
      exact mul_pos (scale_pos _) (lt_of_le_of_ne (hu.trans hz.1) hn.symm)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure (MetricFamily.measurable_lengthOn _).aestronglyMeasurable
      (measurable_metric r).aemeasurable).mpr
    simp only [Function.comp_def,total_metric]
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le
      (μ := (volume : Measure ℝ)) (row_order r (List.getElem_mem ..))).mp
      ((continuous_const.mul continuous_id).intervalIntegrable ..)

theorem admissible : packing.Admissible := by
  apply weighted.dilate_admissible (by norm_num)
  intro i
  obtain ⟨hfin, hconn, hpos, hint⟩ := raw_admissible i
  exact ⟨@Measure.smul_finite _ _ (raw.law i) hfin _ ENNReal.ofReal_ne_top, hconn,
    Measure.ae_smul_measure hpos _, hint.smul_measure ENNReal.ofReal_ne_top⟩

private theorem sum_rows {A : Type*} [AddCommMonoid A] (f : Row → A) :
    (∑ i : Fin table.length, f table[i]) = (table.map f).sum := by
  rw [← Fin.sum_ofFn]; congr 1

private theorem row_measure (r : Row) :
    (∑ t ∈ Mesh.cycles (labelled r.graph), r.law.map (MetricFamily.lengthOn t)) =
      ((spectrum r.graph).map (fun s => (r.band s).measure)).sum := by
  rw [row_capacity_measure, enumerate_measures]
  exact congrArg List.sum (List.map_congr_left (fun _ h => row_pushforward h))

private theorem raw_cycle_measure : raw.cycleMeasure = (tableBands.map Band.measure).sum := by
  change (∑ i : Fin table.length, ∑ t ∈ Mesh.cycles (labelled table[i].graph),
    table[i].law.map (MetricFamily.lengthOn t)) = _
  simp_rw [row_measure]
  rw [sum_rows (fun r => ((spectrum r.graph).map (fun s => (r.band s).measure)).sum)]
  unfold tableBands
  generalize table = rs
  induction rs with
  | nil => simp
  | cons r rs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_map, Function.comp_def, ih]

private theorem raw_capacity : raw.cycleMeasure ≤ ENNReal.ofReal (3447/10000 : ℝ) • volume := by
  rw [raw_cycle_measure, ← withDensity_axisDensity, ← withDensity_const]
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro x
  rcases le_or_gt 0 x with hx|hx
  · rw [density_cell tableBands x hx]
    apply ENNReal.ofReal_le_ofReal
    have h : (height ⌊4800*x⌋₊ tableBands : ℝ) ≤ 3447 * 720 := by exact_mod_cast capacity_cells _
    linarith
  · simp [density_negative tableBands x hx]

private theorem transported_capacity {ι : Type} [Fintype ι] (F G : MetricFamily ι)
    (eqn : G = (scaleMass F (10000/3447)).dilate (1/25))
    (h : F.cycleMeasure ≤ ENNReal.ofReal (3447/10000 : ℝ) • volume) :
    G.cycleMeasure ≤ volume := by
  rw [eqn]
  apply MetricFamily.dilate_capacity _ (by norm_num : (0 : ℝ) < 1/25)
  rw [scaleMass_cycles]
  exact cancel_bound _ h

theorem capacity : packing.cycleMeasure ≤ volume :=
  transported_capacity raw packing rfl raw_capacity

private theorem rank_row (r : Row) (hr : r ∈ table) :
    (r.graph.rank : ℝ) * r.law.real univ = (rankNum r : ℝ)/800000 := by
  rw [Row.law, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (row_nonneg _), Measure.map_apply (measurable_metric _) MeasurableSet.univ,
    preimage_univ]
  simp only [Row.intervalLaw, Measure.restrict_apply_univ, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (row_order r hr))]
  simp [Row.u, Row.v, Row.w, rankNum, Nat.cast_sub (ordered r hr)]
  ring

private theorem cost_row (r : Row) (hr : r ∈ table) :
    (∫ x, MetricFamily.lengthOn univ x ∂r.law) = (costNum r : ℝ)/128000000 := by
  rw [Row.law, integral_smul_measure, ENNReal.toReal_ofReal (row_nonneg _), smul_eq_mul,
    integral_map (measurable_metric _).aemeasurable (MetricFamily.measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [total_metric]
  unfold Row.intervalLaw
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (row_order r hr),
    intervalIntegral.integral_const_mul, integral_id]
  simp [Row.u,Row.v,Row.w,costNum,Nat.cast_sub (Nat.pow_le_pow_left (ordered r hr) 2)]
  ring

theorem integrated_rank : packing.integratedRank = 281789 / 229800 := by
  rw [packing, MetricFamily.dilate_rank _ (by norm_num)]
  rw [weighted, scaleMass_rank _ (by norm_num)]
  change 1/25 * (10000/3447 * (∑ i : Fin table.length,
    (table[i].graph.rank : ℝ) * table[i].law.real univ)) = _
  rw [sum_rows (fun r => (r.graph.rank : ℝ) * r.law.real univ), sum_ratio _ _ _ _ rank_row,
    show (table.map rankNum).sum = 8453670 by decide]
  norm_num

theorem integrated_cost : packing.integratedCost = 23504871 / 38300000 := by
  rw [packing, MetricFamily.dilate_cost _ (by norm_num)]
  rw [weighted, scaleMass_cost _ (by norm_num)]
  change (1/25)^2 * (10000/3447 * (∑ i : Fin table.length,
    ∫ x, MetricFamily.lengthOn univ x ∂table[i].law)) = _
  rw [sum_rows (fun r => ∫ x, MetricFamily.lengthOn univ x ∂r.law), sum_ratio _ _ _ _ cost_row,
    show (table.map costNum).sum = 16923507120 by decide]
  norm_num

theorem scaled_profit :
    4 * (packing.integratedRank - packing.integratedCost) = 70379887 / 28725000 := by
  rw [integrated_rank, integrated_cost]
  norm_num

/-- The printed nine rows bound the graph-theoretic sharp coefficient. -/
theorem coefficient_lower_bound :
    (49/20 + 3637/28725000 : ℝ) ≤ sharpCoefficient^2 := by
  have h := lemma_5_1 packing admissible capacity (by rw [integrated_cost]; norm_num)
  rw [integrated_rank, integrated_cost] at h
  exact le_trans (by norm_num) h

/-- The proposed value of Lai and Liu is strictly below the graph coefficient. -/
theorem lai_liu_strict : Real.sqrt 22 / 3 < sharpCoefficient := by
  have old := Real.sq_sqrt (show (0:ℝ) ≤ 22 by norm_num)
  have positive := coefficient_bounds.1
  have bound := coefficient_lower_bound
  nlinarith [Real.sqrt_nonneg 22]

end
end DistinctCycleLengths.V2FiveGraph
