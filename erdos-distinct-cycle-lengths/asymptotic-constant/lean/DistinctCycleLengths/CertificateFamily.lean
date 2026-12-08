module
public import DistinctCycleLengths.MetricPacking
public import DistinctCycleLengths.CertificateDensity
public import DistinctCycleLengths.CertificateTemplates
public import DistinctCycleLengths.PaperStatements

/-! Applying a single metric-family packing statement to the submitted
18 rows. The measure on edge-length vectors is the image of the row's
scale-parameter interval under its diagonal parametrization. -/
@[expose] public section
namespace DistinctCycleLengths.Certificate
open Finset MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

def Shape.scaleFactor (g : Shape) : ℝ := (g.rank : ℝ)/g.edges.length
def Row.metric (r : Row) (z : ℝ) : Fin r.graph.edges.length → ℝ := fun _ => r.graph.scaleFactor*z
def Row.intervalLaw (r : Row) : Measure ℝ := volume.restrict (Ico r.u r.v)
def Row.law (r : Row) : Measure (Fin r.graph.edges.length → ℝ) :=
  ENNReal.ofReal r.w • r.intervalLaw.map r.metric

def packingFamily : MetricFamily (Fin rows.length) where
  edges i := rows[i].graph.edges.length
  vertices i := rows[i].graph.order
  graph i := labelled rows[i].graph
  law i := rows[i].law

private theorem scale_pos (g : Shape) : 0 < g.scaleFactor := by
  have hr : 0 < g.rank := by cases g <;> decide
  have hm : 0 < g.edges.length := by cases g <;> decide
  exact div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hm)

private theorem total_factor (g : Shape) : (g.edges.length : ℝ)*g.scaleFactor = g.rank := by
  have hm : 0 < g.edges.length := by cases g <;> decide
  unfold Shape.scaleFactor
  field_simp

private theorem measurable_metric (r : Row) : Measurable r.metric :=
  Measurable.of_eval fun _ => measurable_const.mul measurable_id

private theorem total_metric (r : Row) (z : ℝ) :
    MetricFamily.lengthOn univ (r.metric z) = (r.graph.rank : ℝ)*z := by
  simp only [MetricFamily.lengthOn,Row.metric,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,total_factor]

private theorem interval_finite (r : Row) : IsFiniteMeasure r.intervalLaw := by
  constructor
  simp [Row.intervalLaw, Real.volume_Ico]

private theorem row_nonneg (r : Row) : 0 ≤ r.w := by unfold Row.w; positivity
private theorem row_le (r : Row) (hr : r ∈ rows) : r.u ≤ r.v := by
  have h := List.all_eq_true.mp row_parameters.2 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Row.u Row.v
  gcongr
  exact_mod_cast h.1.le

set_option backward.isDefEq.respectTransparency false in
theorem packingFamily_admissible : packingFamily.Admissible := by
  intro i
  let r := rows[i]
  have hr : r ∈ rows := List.getElem_mem ..
  let := interval_finite r
  let := Measure.isFiniteMeasure_map r.intervalLaw r.metric
  change IsFiniteMeasure r.law ∧ _ ∧ (∀ᵐ x ∂r.law, ∀ e, 0 < x e) ∧ Integrable (MetricFamily.lengthOn univ) r.law
  refine ⟨Measure.smul_finite _ ENNReal.ofReal_ne_top,template_connected _,?_,?_⟩
  · apply Measure.ae_smul_measure
    apply (ae_map_iff (measurable_metric r).aemeasurable ?_).mpr
    · have near := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := r.u) (b := r.v))
      have nz := ((volume : Measure ℝ).restrict (Ico r.u r.v)).ae_ne 0
      filter_upwards [near,nz] with z hz hn e
      have hu : 0 ≤ r.u := by unfold Row.u; positivity
      exact mul_pos (scale_pos _) (lt_of_le_of_ne (hu.trans hz.1) hn.symm)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure (MetricFamily.measurable_lengthOn _).aestronglyMeasurable
      (measurable_metric r).aemeasurable).mpr
    have hc : Continuous (fun z : ℝ => (r.graph.rank : ℝ)*z) := continuous_const.mul continuous_id
    simp only [Function.comp_def,total_metric]
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le (μ := (volume : Measure ℝ)) (row_le r hr)).mp (hc.intervalIntegrable ..)

private theorem rowRank (r : Row) (hr : r ∈ rows) :
    (r.graph.rank : ℝ)*r.law.real univ = r.rankIntegral := by
  rw [Row.law,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (row_nonneg _),Measure.map_apply (measurable_metric _) MeasurableSet.univ,
    preimage_univ]
  simp [Row.rankIntegral,Row.intervalLaw,Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (row_le r hr))]
  ring_nf
  simp

private theorem rowCost (r : Row) (hr : r ∈ rows) :
    (∫ x, MetricFamily.lengthOn univ x ∂r.law) = r.costIntegral := by
  rw [Row.law,integral_smul_measure,ENNReal.toReal_ofReal (row_nonneg _),smul_eq_mul,
    integral_map (measurable_metric _).aemeasurable (MetricFamily.measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [total_metric]
  unfold Row.costIntegral Row.intervalLaw
  rw [intervalIntegral.integral_of_le (row_le r hr),integral_Ico_eq_integral_Ioc]
  rw [integral_const_mul (r.graph.rank : ℝ) (fun z : ℝ => z),
    integral_const_mul ((r.graph.rank : ℝ)*r.w) (fun z : ℝ => z)]
  ring

private theorem rows_sum {α : Type*} [AddCommMonoid α] (f : Row → α) :
    (∑ i : Fin rows.length, f rows[i]) = (rows.map f).sum := by
  rw [← Fin.sum_ofFn]
  congr 1

theorem packingFamily_rank : packingFamily.integratedRank = 969991/800000 := by
  rw [← rank_integral, ← rows_sum]
  apply sum_congr rfl
  intro i _
  exact rowRank rows[i] (List.getElem_mem ..)

theorem packingFamily_cost : packingFamily.integratedCost = 614361/1024000 := by
  rw [← cost_integral, ← rows_sum]
  apply sum_congr rfl
  intro i _
  exact rowCost rows[i] (List.getElem_mem ..)


private theorem measure_for_trace (r : Row) (w : ℕ × Trace) (hw : w ∈ walks r.graph) :
    r.law.map (MetricFamily.lengthOn (traceEdges r.graph w.2)) = r.singleCycle w.2.length := by
  obtain ⟨hlen,hfactor⟩ := (show _ ∧ _ from
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (trace_lengths r.graph) w hw)))
  have hc : (traceEdges r.graph w.2).card = w.2.length := of_decide_eq_true (by simpa using hlen)
  have han : lengthUnits r.graph w.2.length * r.graph.edges.length = 60 * w.2.length * r.graph.rank := by
    simpa using hfactor
  have hcast : (lengthUnits r.graph w.2.length : ℝ) * r.graph.edges.length = 60*w.2.length*r.graph.rank := by
    exact_mod_cast han
  have hm : 0 < r.graph.edges.length := by cases r.graph <;> decide
  have hcoef : (w.2.length : ℝ)*r.graph.scaleFactor = lengthFactor r.graph w.2.length := by
    unfold Shape.scaleFactor lengthFactor
    field_simp
    linarith
  rw [Row.law, Row.singleCycle, Measure.map_smul _ (MetricFamily.measurable_lengthOn _).aemeasurable,
    Measure.map_map (MetricFamily.measurable_lengthOn _) (measurable_metric _)]
  congr 2
  funext z
  simp only [Function.comp_def,MetricFamily.lengthOn, Row.metric, sum_const, nsmul_eq_mul,hc,
    ← mul_assoc,hcoef]

private theorem row_capacity_measure (r : Row) :
    (∑ t ∈ Mesh.cycles (labelled r.graph), r.law.map (MetricFamily.lengthOn t)) =
      ((cycleSizes r.graph).map r.singleCycle).sum := by
  rw [template_cycles,traceCycles,List.sum_toFinset _ (trace_labels_nodup _)]
  simp only [cycleSizes,List.map_map]
  congr 1
  exact List.map_congr_left (fun w hw => measure_for_trace r w hw)

theorem packingFamily_capacity : packingFamily.cycleMeasure ≤ volume := by
  apply le_trans _ enumerated_capacity
  apply le_of_eq
  change (∑ i : Fin rows.length, ∑ t ∈ Mesh.cycles (labelled rows[i].graph),
    rows[i].law.map (MetricFamily.lengthOn t)) = _
  simp_rw [row_capacity_measure]
  exact rows_sum (fun r => ((cycleSizes r.graph).map r.singleCycle).sum)

/-- The only additional input for the lower half of Theorem 1.4 is precisely
Lemma 5.1 for finite metric families. -/
theorem numericalBounds_of_metricPacking (h : MetricPackingBound) : Paper.numericalBounds := by
  have hp := h packingFamily packingFamily_admissible packingFamily_capacity
    (by rw [packingFamily_cost]; norm_num)
  rw [packingFamily_rank, packingFamily_cost] at hp
  have lo : (49/20 : ℝ) < sharpCoefficient^2 :=
    lt_of_lt_of_le (by norm_num) hp
  have hC := coefficient_bounds.1
  have lower := (Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 49/20) lo)
  rw [Real.sqrt_sq hC] at lower
  exact ⟨lower,SpanningTree.sharpCoefficient_tree_upper.1,SpanningTree.sharpCoefficient_tree_upper.2.2⟩

end
end DistinctCycleLengths.Certificate
