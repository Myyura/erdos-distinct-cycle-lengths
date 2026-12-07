module
public import DistinctCycleLengths.V2K14Sphere

/-! Joint edge laws on the three- and five-dimensional spherical charts.
For each cycle the vector parameters are added before taking the
projection on the shared random direction. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset Set MeasureTheory MetricFamily Sphere
open scoped ENNReal Classical
noncomputable section

structure SphereRow where
  base : AffineRow
  dim : ℕ
  shifts : List (List ℤ)

namespace SphereRow

def entry (r : SphereRow) (e j : ℕ) : ℤ := ((r.shifts[e]?.getD [])[j]?).getD 0

def center (r : SphereRow) (e : Fin r.base.edges) : ℝ := (r.base.weights[e.val].1 : ℝ)
def vector (r : SphereRow) (e : Fin r.base.edges) : E r.dim :=
  WithLp.toLp 2 (fun i => (r.entry e.val i.val : ℝ))

def valid (r : SphereRow) : Bool := r.base.valid && (List.range r.base.edges).all (fun e =>
  let w := r.base.weights[e]?.getD default
  decide (w.1 = w.2 ∧ (∑ i : Fin r.dim, (r.entry e i.val)^2) < (w.1:ℤ)^2))

def factor (r : SphereRow) : ℝ := AffineRow.scale/r.base.edgeDen
def metric (r : SphereRow) (x : E r.dim) (e : Fin r.base.edges) : ℝ :=
  r.factor*(r.center e+projection (r.vector e) x)
def law (r : SphereRow) := ENNReal.ofReal r.base.weight • (reference r.dim).map r.metric

theorem measurable_metric (r : SphereRow) : Measurable r.metric :=
  Measurable.of_eval (fun _ => measurable_const.mul (measurable_const.add (measurable_projection _)))

theorem safe (r : SphereRow) (ok : r.valid = true) (e : Fin r.base.edges) :
    r.base.weights[e.val].1 = r.base.weights[e.val].2 ∧ ‖r.vector e‖ < r.center e := by
  have hb := ok
  simp only [valid,Bool.and_eq_true] at hb
  have step := List.all_eq_true.mp hb.2 e.val (List.mem_range.mpr e.isLt)
  simp only [decide_eq_true_eq,List.getElem?_eq_getElem e.isLt,Option.getD_some] at step
  refine ⟨step.1,?_⟩
  have s : ‖r.vector e‖^2 < (r.center e)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j : Fin r.dim, (r.entry e.val j.val:ℝ)^2) < (r.base.weights[e.val].1:ℝ)^2
    exact_mod_cast step.2
  have nn : 0 ≤ r.center e := Nat.cast_nonneg _
  nlinarith only [s,nn,norm_nonneg (r.vector e)]

theorem physical (r : SphereRow) (ok : r.valid = true) : ∀ x e, 0 < r.metric x e := by
  have hb := ok
  simp only [valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at hb
  have fp : 0 < r.factor := div_pos (by norm_num [AffineRow.scale]) (Nat.cast_pos.mpr hb.1.1.2.1)
  intro x e
  apply mul_pos fp
  have h := projection_bound (r.vector e) x
  rw [Real.norm_eq_abs] at h
  linarith only [(r.safe ok e).2,neg_abs_le (projection (r.vector e) x),h]

theorem length_metric (r : SphereRow) (C : Finset (Fin r.base.edges)) (x : E r.dim) :
    lengthOn C (r.metric x) = r.factor*((∑ e ∈ C, r.center e) + projection (∑ e ∈ C,r.vector e) x) := by
  unfold lengthOn metric projection
  rw [← mul_sum,sum_add_distrib,sum_inner]

theorem row_mass (r : SphereRow) : r.law.real Set.univ = r.base.weight := by
  simp [law,Measure.real,Measure.map_apply r.measurable_metric MeasurableSet.univ,
    r.base.weight_nonnegative]

theorem row_integrable (r : SphereRow) : Integrable (lengthOn univ) r.law := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable r.measurable_metric.aemeasurable).mpr
  simp only [Function.comp_def,length_metric]
  exact ((integrable_const _).add (integrable_projection _)).const_mul _

theorem row_mean (r : SphereRow) :
    (∫ x, lengthOn univ x ∂r.law) = r.base.weight*lengthOn univ r.base.start := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal r.base.weight_nonnegative,smul_eq_mul,
    integral_map r.measurable_metric.aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [length_metric]
  rw [integral_const_mul,integral_add (integrable_const _) (integrable_projection _),
    integral_projection,add_zero,integral_const]
  simp only [probReal_univ,one_smul]
  congr 1
  unfold lengthOn AffineRow.start center factor
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring

theorem row_gain (r : SphereRow) (ok : r.valid = true) :
    2*((r.base.edges+1-r.base.vertices:ℕ):ℝ)*r.law.real Set.univ -
      (∫ x, lengthOn univ x ∂r.law) = (r.base.gain:ℝ) := by
  have endpoints : r.base.start = r.base.finish := by
    funext e
    simp only [AffineRow.start,AffineRow.finish,(r.safe ok e).1]
  have eq := r.base.row_gain
  rw [r.base.row_mass] at eq
  have mean := V2Affine.mean_cost r.base.weight r.base.weight_nonnegative r.base.start r.base.finish
  change (∫ x, lengthOn univ x ∂r.base.law) = _ at mean
  rw [← endpoints] at mean
  rw [row_mass,row_mean]
  linarith only [eq,mean]

end SphereRow

def sphereFamily (rs : List SphereRow) : MetricFamily (Fin rs.length) where
  edges i := rs[i].base.edges
  vertices i := rs[i].base.vertices
  graph i := rs[i].base.graph
  law i := rs[i].law

theorem sphereFamily_admissible (rs : List SphereRow) (valid : rs.all SphereRow.valid = true) :
    (sphereFamily rs).Admissible := fun i => by
  let r := rs[i]
  have ok := List.all_eq_true.mp valid r (List.getElem_mem ..)
  refine ⟨@Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map (reference r.dim) r.metric) _
    ENNReal.ofReal_ne_top,r.base.connected,?_,r.row_integrable⟩
  change ∀ᵐ x ∂r.law, ∀ e : Fin r.base.edges, 0 < x e
  apply Measure.ae_smul_measure
  apply (ae_map_iff r.measurable_metric.aemeasurable ?_).mpr
  · exact Filter.Eventually.of_forall (r.physical ok)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))

theorem sphereFamily_gain (rs : List SphereRow) (ok : rs.all SphereRow.valid = true) :
    2*(sphereFamily rs).integratedRank - (sphereFamily rs).integratedCost =
      ((rs.map (fun r => r.base.gain)).sum:ℚ) := by
  change 2*(∑ i : Fin rs.length, _ * rs[i].law.real Set.univ) -
    (∑ i : Fin rs.length, ∫ x, lengthOn univ x ∂rs[i].law) = _
  rw [mul_sum,← sum_sub_distrib]
  push_cast
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  rw [List.map_map,← List.ofFn_getElem_eq_map rs (Rat.cast ∘ (fun r : SphereRow => r.base.gain))]
  apply congrArg List.ofFn
  funext i
  rw [← mul_assoc]
  exact rs[i].row_gain (List.all_eq_true.mp ok _ (List.getElem_mem ..))

end
end DistinctCycleLengths.V2K14Fixed
