module
public import DistinctCycleLengths.MetricTreePrice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The metric families of Sections 3 and 5. A measure is carried on the
Euclidean space of edge lengths for each labelled graph. The cycle measure
counts cycles with multiplicity, even when the lengths of two cycles agree. -/
@[expose] public section
namespace DistinctCycleLengths
open MeasureTheory Finset Set
open scoped ENNReal Classical

structure MetricFamily (ι : Type*) where
  edges : ι → ℕ
  vertices : ι → ℕ
  graph : ∀ i, Mesh.Edges (edges i) (vertices i)
  law : ∀ i, Measure (Fin (edges i) → ℝ)

namespace MetricFamily
variable {ι : Type*} [Fintype ι] (F : MetricFamily ι)

def lengthOn {m : ℕ} (t : Finset (Fin m)) (x : Fin m → ℝ) := ∑ e ∈ t, x e

theorem measurable_lengthOn {m} (t : Finset (Fin m)) : Measurable (lengthOn t) :=
  Finset.measurable_fun_sum _ fun e _ => measurable_pi_apply e

def Admissible : Prop := ∀ i, IsFiniteMeasure (F.law i) ∧
  Mesh.connectedOn (F.graph i) univ univ = true ∧
  (∀ᵐ x ∂F.law i, ∀ e, 0 < x e) ∧ Integrable (lengthOn univ) (F.law i)

noncomputable def integratedRank : ℝ :=
  ∑ i, ((F.edges i + 1 - F.vertices i : ℕ) : ℝ) * (F.law i).real univ

noncomputable def integratedCost : ℝ :=
  ∑ i, ∫ x, lengthOn univ x ∂F.law i

noncomputable def cycleMeasure : Measure ℝ :=
  ∑ i, ∑ t ∈ Mesh.cycles (F.graph i), (F.law i).map (lengthOn t)

def scaled {m : ℕ} (s : ℝ) (x : Fin m → ℝ) := fun e => s*x e

theorem measurable_scaled {m} (s : ℝ) : Measurable (scaled (m := m) s) :=
  Measurable.of_eval fun e => measurable_const.mul (measurable_pi_apply e)

noncomputable def dilate (s : ℝ) : MetricFamily ι :=
  { F with law := fun i => ENNReal.ofReal s • (F.law i).map (scaled s) }

theorem length_scaled {m} (s : ℝ) (t : Finset (Fin m)) (x : Fin m → ℝ) :
    lengthOn t (scaled s x) = s*lengthOn t x := by simp [lengthOn,scaled,mul_sum]

theorem dilate_rank {s : ℝ} (hs : 0 < s) : (F.dilate s).integratedRank = s*F.integratedRank := by
  unfold integratedRank dilate
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le,
    Measure.map_apply (measurable_scaled _ ) MeasurableSet.univ,preimage_univ]
  ring

theorem dilate_cost {s : ℝ} (hs : 0 < s) : (F.dilate s).integratedCost = s^2*F.integratedCost := by
  unfold integratedCost dilate
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_smul_measure,ENNReal.toReal_ofReal hs.le,smul_eq_mul,
    integral_map (measurable_scaled _).aemeasurable (measurable_lengthOn _).aestronglyMeasurable]
  simp_rw [length_scaled,integral_const_mul]
  ring

theorem dilate_cycleMeasure (s : ℝ) :
    (F.dilate s).cycleMeasure = ENNReal.ofReal s • F.cycleMeasure.map (s * ·) := by
  have hm := measurable_const_mul s
  unfold cycleMeasure dilate
  rw [Measure.map_finset_sum' hm.aemeasurable,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [Measure.map_finset_sum hm.aemeasurable,smul_sum]
  apply sum_congr rfl
  intro t _
  rw [Measure.map_smul _ (measurable_lengthOn t).aemeasurable,Measure.map_map (measurable_lengthOn _) (measurable_scaled _),
    Measure.map_map hm (measurable_lengthOn _)]
  congr 2
  funext x
  exact length_scaled ..

theorem dilate_capacity {s : ℝ} (hs : 0 < s) (h : F.cycleMeasure ≤ volume) :
    (F.dilate s).cycleMeasure ≤ volume := by
  rw [dilate_cycleMeasure]
  calc
    _ ≤ ENNReal.ofReal s • (volume : Measure ℝ).map (s * ·) :=
      fun t => mul_le_mul_right (Measure.map_mono h (measurable_const_mul s) t) _
    _ = _ := by
      rw [Real.map_volume_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs),smul_smul,
        ← ENNReal.ofReal_mul hs.le,mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one,one_smul]

omit [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
theorem dilate_admissible {s : ℝ} (hs : 0 < s) (h : F.Admissible) : (F.dilate s).Admissible := by
  intro i
  obtain ⟨fin,conn,pos,cost⟩ := h i
  let := fin
  refine ⟨?_,conn,?_,?_⟩
  · let := Measure.isFiniteMeasure_map (F.law i) (scaled s)
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  · apply Measure.ae_smul_measure
    apply (ae_map_iff (measurable_scaled s).aemeasurable ?_).mpr
    · filter_upwards [pos] with x hx e using mul_pos hs (hx e)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (measurable_pi_apply e))
  · apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable
      (measurable_scaled s).aemeasurable).mpr
    simpa [dilate,Function.comp_def,length_scaled] using cost.const_mul s

end MetricFamily
end DistinctCycleLengths
