module
public import DistinctCycleLengths.V2K14ProductNoise

/-! Joint edge laws on an independent box or a product of two spheres. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset Set MeasureTheory MetricFamily
open scoped ENNReal Classical
noncomputable section

structure ProductRow where
  base : AffineRow
  shape : ProductChart
  shifts : List (List ℤ)

namespace ProductRow

def entry (r : ProductRow) (e j : ℕ) : ℤ := ((r.shifts[e]?.getD [])[j]?).getD 0

def center (r : ProductRow) (e : Fin r.base.edges) : ℝ := (r.base.weights[e.val].1 : ℝ)
def offset (r : ProductRow) (e : Fin r.base.edges) (x : r.shape.noise.State) : ℝ :=
  ∑ i : Fin r.shape.dim, (r.entry e.val i.val : ℝ)*r.shape.noise.signal i x

def valid (r : ProductRow) : Bool := r.base.valid && (List.range r.base.edges).all (fun e =>
  let w := r.base.weights[e]?.getD default
  decide (w.1 = w.2 ∧ (∑ i : Fin r.shape.dim, |r.entry e i.val|) < (w.1:ℤ)))

def factor (r : ProductRow) : ℝ := AffineRow.scale/r.base.edgeDen
def metric (r : ProductRow) (x : r.shape.noise.State) (e : Fin r.base.edges) : ℝ :=
  r.factor*(r.center e+r.offset e x)
def law (r : ProductRow) := ENNReal.ofReal r.base.weight • r.shape.noise.μ.map r.metric

theorem measurable_offset (r : ProductRow) (e : Fin r.base.edges) : Measurable (r.offset e) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (r.shape.noise.measurable i)

theorem measurable_metric (r : ProductRow) : Measurable r.metric :=
  Measurable.of_eval (fun e => measurable_const.mul (measurable_const.add (r.measurable_offset e)))

theorem integrable_offset (r : ProductRow) (e : Fin r.base.edges) : Integrable (r.offset e) r.shape.noise.μ :=
  integrable_finsetSum _ fun i _ => (r.shape.noise.integrable i).const_mul _

theorem mean_offset (r : ProductRow) (e : Fin r.base.edges) : (∫ x, r.offset e x ∂r.shape.noise.μ) = 0 := by
  unfold offset
  rw [integral_finsetSum _ (fun i _ => (r.shape.noise.integrable i).const_mul _)]
  simp only [integral_const_mul,r.shape.noise.mean,mul_zero,sum_const_zero]

theorem safe (r : ProductRow) (ok : r.valid = true) (e : Fin r.base.edges) :
    r.base.weights[e.val].1 = r.base.weights[e.val].2 ∧
      ∀ x, |r.offset e x| < r.center e := by
  have hb := ok
  simp only [valid,Bool.and_eq_true] at hb
  have step := List.all_eq_true.mp hb.2 e.val (List.mem_range.mpr e.isLt)
  simp only [decide_eq_true_eq,List.getElem?_eq_getElem e.isLt,Option.getD_some] at step
  refine ⟨step.1,fun x => ?_⟩
  calc
    |r.offset e x| ≤ ∑ i, |(r.entry e.val i.val : ℝ)*r.shape.noise.signal i x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin r.shape.dim, |(r.entry e.val i.val : ℝ)| := sum_le_sum fun i _ => by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (r.shape.noise.bounded i x) (abs_nonneg (r.entry e.val i.val : ℝ))
    _ < r.center e := by unfold center; exact_mod_cast step.2

theorem physical (r : ProductRow) (ok : r.valid = true) : ∀ x e, 0 < r.metric x e := by
  have hb := ok
  simp only [valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at hb
  have fp : 0 < r.factor := div_pos (by norm_num [AffineRow.scale]) (Nat.cast_pos.mpr hb.1.1.2.1)
  intro x e
  apply mul_pos fp
  linarith only [(r.safe ok e).2 x,neg_abs_le (r.offset e x)]

theorem length_metric (r : ProductRow) (C : Finset (Fin r.base.edges)) (x : r.shape.noise.State) :
    lengthOn C (r.metric x) = r.factor*((∑ e ∈ C, r.center e) + ∑ e ∈ C,r.offset e x) := by
  unfold lengthOn metric
  rw [← mul_sum,sum_add_distrib]

theorem row_mass (r : ProductRow) : r.law.real Set.univ = r.base.weight := by
  simp [law,Measure.real,Measure.map_apply r.measurable_metric MeasurableSet.univ,
    r.base.weight_nonnegative]

theorem row_integrable (r : ProductRow) : Integrable (lengthOn univ) r.law := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable r.measurable_metric.aemeasurable).mpr
  simp only [Function.comp_def,length_metric]
  exact ((integrable_const _).add (integrable_finsetSum _ fun e _ => r.integrable_offset e)).const_mul _

theorem row_mean (r : ProductRow) :
    (∫ x, lengthOn univ x ∂r.law) = r.base.weight*lengthOn univ r.base.start := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal r.base.weight_nonnegative,smul_eq_mul,
    integral_map r.measurable_metric.aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [length_metric]
  rw [integral_const_mul,integral_add (integrable_const _) (integrable_finsetSum _ fun e _ => r.integrable_offset e),
    integral_finsetSum _ (fun e _ => r.integrable_offset e),integral_const]
  simp only [r.mean_offset,sum_const_zero,add_zero,probReal_univ,one_smul]
  congr 1
  unfold lengthOn AffineRow.start center factor
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring

theorem row_gain (r : ProductRow) (ok : r.valid = true) :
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

end ProductRow

def productFamily (rs : List ProductRow) : MetricFamily (Fin rs.length) where
  edges i := rs[i].base.edges
  vertices i := rs[i].base.vertices
  graph i := rs[i].base.graph
  law i := rs[i].law

theorem productFamily_admissible (rs : List ProductRow) (valid : rs.all ProductRow.valid = true) :
    (productFamily rs).Admissible := fun i => by
  let r := rs[i]
  have ok := List.all_eq_true.mp valid r (List.getElem_mem ..)
  refine ⟨@Measure.smul_finite _ _ _ (Measure.isFiniteMeasure_map r.shape.noise.μ r.metric) _
    ENNReal.ofReal_ne_top,r.base.connected,?_,r.row_integrable⟩
  change ∀ᵐ x ∂r.law, ∀ e : Fin r.base.edges, 0 < x e
  apply Measure.ae_smul_measure
  apply (ae_map_iff r.measurable_metric.aemeasurable ?_).mpr
  · exact Filter.Eventually.of_forall (r.physical ok)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))

theorem productFamily_gain (rs : List ProductRow) (ok : rs.all ProductRow.valid = true) :
    2*(productFamily rs).integratedRank - (productFamily rs).integratedCost =
      ((rs.map (fun r => r.base.gain)).sum:ℚ) := by
  change 2*(∑ i : Fin rs.length, _ * rs[i].law.real Set.univ) -
    (∑ i : Fin rs.length, ∫ x, lengthOn univ x ∂rs[i].law) = _
  rw [mul_sum,← sum_sub_distrib]
  push_cast
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  rw [List.map_map,← List.ofFn_getElem_eq_map rs (Rat.cast ∘ (fun r : ProductRow => r.base.gain))]
  apply congrArg List.ofFn
  funext i
  rw [← mul_assoc]
  exact rs[i].row_gain (List.all_eq_true.mp ok _ (List.getElem_mem ..))

end
end DistinctCycleLengths.V2K14Fixed
