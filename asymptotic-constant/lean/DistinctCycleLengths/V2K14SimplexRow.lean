module
public import DistinctCycleLengths.V2K14Simplex

/-! Edge lengths in a simplex chart are barycentric combinations of the
tabulated corner lengths. The same point and cyclic vertex labelling
are used for all edges. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed
open Finset Set MeasureTheory MetricFamily Simplex
open scoped ENNReal Classical
noncomputable section

structure SimplexRow where
  base : AffineRow
  dim : ℕ
  corners : List (List ℕ)

namespace SimplexRow

def entry (r : SimplexRow) (e i : ℕ) : ℕ := ((r.corners[e]?.getD [])[i]?).getD 0

def valid (r : SimplexRow) : Bool := r.base.valid && (List.range r.base.edges).all (fun e =>
  let w := r.base.weights[e]?.getD default
  decide (w.1 = w.2 ∧ (∑ i : Fin (r.dim+1), r.entry e i.val) = w.1 ∧
    ∀ i : Fin (r.dim+1), 0 < r.entry e i.val))

def factor (r : SimplexRow) : ℝ := AffineRow.scale*(r.dim+1)/r.base.edgeDen
def share (r : SimplexRow) : ℝ := r.base.weight/(r.dim+1)
def metric (r : SimplexRow) (j : Fin (r.dim+1)) (x : E r.dim) (e : Fin r.base.edges) : ℝ :=
  r.factor*chart (fun h => (r.entry e h:ℝ)) j x
def chartLaw (r : SimplexRow) (j : Fin (r.dim+1)) := (reference r.dim).map (r.metric j)
def law (r : SimplexRow) := ENNReal.ofReal r.share • ∑ j, r.chartLaw j

theorem measurable_metric (r : SimplexRow) (j) : Measurable (r.metric j) :=
  Measurable.of_eval (fun e => measurable_const.mul (chart_continuous (fun h => (r.entry e h:ℝ)) j).measurable)

theorem fields (r : SimplexRow) (ok : r.valid = true) (e : Fin r.base.edges) :
    r.base.weights[e.val].1 = r.base.weights[e.val].2 ∧
    (∑ i : Fin (r.dim+1), r.entry e.val i.val) = r.base.weights[e.val].1 ∧
    ∀ i : Fin (r.dim+1), 0 < r.entry e.val i.val := by
  simp only [valid,Bool.and_eq_true] at ok
  have q := List.all_eq_true.mp ok.2 e.val (List.mem_range.mpr e.isLt)
  simp only [decide_eq_true_eq,List.getElem?_eq_getElem e.isLt,Option.getD_some] at q
  exact ⟨q.1,q.2.1,fun i => q.2.2 i⟩

theorem length_integrable (r : SimplexRow) (j) :
    Integrable (fun x => lengthOn univ (r.metric j x)) (reference r.dim) :=
  integrable_finsetSum _ fun e _ => (chart_integrable (fun h => (r.entry e h:ℝ)) j).const_mul _

theorem chart_integrable_cost (r : SimplexRow) (j) :
    Integrable (lengthOn univ) (r.chartLaw j) :=
  (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable
    (r.measurable_metric j).aemeasurable).mpr (r.length_integrable j)

theorem integrable_cost (r : SimplexRow) : Integrable (lengthOn univ) r.law := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact integrable_finsetSum_measure.mpr fun j _ => r.chart_integrable_cost j

instance finite_chartLaw (r : SimplexRow) (j) : IsProbabilityMeasure (r.chartLaw j) :=
  (Measure.isProbabilityMeasure_map_iff (r.measurable_metric j).aemeasurable).mpr inferInstance

instance finite_law (r : SimplexRow) : IsFiniteMeasure r.law := by
  unfold law
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem law_positive (r : SimplexRow) (ok : r.valid = true) : ∀ᵐ x ∂r.law, ∀ e, 0 < x e := by
  have h := ok
  simp only [valid,AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have fp : 0 < r.factor := div_pos (by dsimp only [AffineRow.scale]; positivity) (Nat.cast_pos.mpr h.1.1.2.1)
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.mpr
  intro j _
  apply (ae_map_iff (r.measurable_metric j).aemeasurable ?_).mpr
  · filter_upwards [ae_interior r.dim] with x hx e
    exact mul_pos fp (chart_pos (fun i => Nat.cast_pos.mpr ((r.fields ok e).2.2 i)) j hx)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))

theorem share_nonneg (r : SimplexRow) : 0 ≤ r.share :=
  div_nonneg r.base.weight_nonnegative (by positivity)

theorem row_mass (r : SimplexRow) : r.law.real Set.univ = r.base.weight := by
  rw [Measure.real,law,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply _ _ Set.univ]
  simp only [measure_univ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal r.share_nonneg,Nat.cast_add,Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)

theorem metric_total (r : SimplexRow) (ok : r.valid = true) (x : E r.dim) :
    (∑ j, lengthOn univ (r.metric j x)) = (r.dim+1 : ℝ)*lengthOn univ r.base.start := by
  unfold lengthOn
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  dsimp only [metric]
  rw [← mul_sum,sum_charts]
  have c : (∑ i : Fin (r.dim+1), (r.entry e.val i.val:ℝ)) = r.base.weights[e.val].1 := by
    exact_mod_cast (r.fields ok e).2.1
  rw [c]
  dsimp only [factor,AffineRow.start]
  ring

theorem row_mean (r : SimplexRow) (ok : r.valid = true) :
    (∫ x, lengthOn univ x ∂r.law) = r.base.weight*lengthOn univ r.base.start := by
  rw [law,integral_smul_measure,ENNReal.toReal_ofReal r.share_nonneg,smul_eq_mul,
    integral_finsetSum_measure (fun j _ => r.chart_integrable_cost j)]
  have each (j) : (∫ x, lengthOn univ x ∂r.chartLaw j) =
      ∫ x, lengthOn univ (r.metric j x) ∂reference r.dim :=
    integral_map (r.measurable_metric j).aemeasurable (measurable_lengthOn _).aestronglyMeasurable
  simp_rw [each]
  rw [← integral_finsetSum _ (fun j _ => r.length_integrable j)]
  simp_rw [r.metric_total ok]
  rw [integral_const,probReal_univ,one_smul,← mul_assoc]
  congr 1
  exact div_mul_cancel₀ _ (by positivity)

theorem row_gain (r : SimplexRow) (ok : r.valid = true) :
    2*((r.base.edges+1-r.base.vertices:ℕ):ℝ)*r.law.real Set.univ -
      (∫ x, lengthOn univ x ∂r.law) = (r.base.gain:ℝ) := by
  have ends : r.base.start = r.base.finish := by
    funext e
    simp only [AffineRow.start,AffineRow.finish,(r.fields ok e).1]
  have eq := r.base.row_gain
  rw [r.base.row_mass] at eq
  have mean := V2Affine.mean_cost r.base.weight r.base.weight_nonnegative r.base.start r.base.finish
  change (∫ x, lengthOn univ x ∂r.base.law) = _ at mean
  rw [← ends] at mean
  rw [row_mass,row_mean r ok]
  linarith only [eq,mean]

end SimplexRow

def simplexFamily (rs : List SimplexRow) : MetricFamily (Fin rs.length) where
  edges i := rs[i].base.edges
  vertices i := rs[i].base.vertices
  graph i := rs[i].base.graph
  law i := rs[i].law

theorem simplexFamily_admissible (rs : List SimplexRow) (valid : rs.all SimplexRow.valid = true) :
    (simplexFamily rs).Admissible := fun i => by
  let r := rs[i]
  have ok := List.all_eq_true.mp valid r (List.getElem_mem ..)
  exact ⟨r.finite_law,r.base.connected,r.law_positive ok,r.integrable_cost⟩

theorem simplexFamily_gain (rs : List SimplexRow) (ok : rs.all SimplexRow.valid = true) :
    2*(simplexFamily rs).integratedRank - (simplexFamily rs).integratedCost =
      ((rs.map (fun r => r.base.gain)).sum:ℚ) := by
  change 2*(∑ i : Fin rs.length, _ * rs[i].law.real Set.univ) -
    (∑ i : Fin rs.length, ∫ x, lengthOn univ x ∂rs[i].law) = _
  rw [mul_sum,← sum_sub_distrib]
  push_cast
  rw [← Fin.sum_ofFn]
  apply congrArg List.sum
  rw [List.map_map,← List.ofFn_getElem_eq_map rs (Rat.cast ∘ (fun r : SimplexRow => r.base.gain))]
  apply congrArg List.ofFn
  funext i
  rw [← mul_assoc]
  exact rs[i].row_gain (List.all_eq_true.mp ok _ (List.getElem_mem ..))

end
end DistinctCycleLengths.V2K14Fixed
