module
public import DistinctCycleLengths.V2K14FixedRow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A simplex chart uses coordinate Lebesgue measure on the region
x_i>0, sum x_i<1. The final barycentric coordinate is the unused
amount. Averaging the cyclic order of the vertices treats every
barycentric coordinate in the same way. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Simplex
open Finset Set MeasureTheory MetricFamily
open scoped BigOperators ENNReal Classical
noncomputable section

abbrev E (d : ℕ) := Fin d → ℝ
def interior (d : ℕ) : Set (E d) := {x | (∀ i, 0 < x i) ∧ (∑ i, x i) < 1}

theorem isOpen_interior (d : ℕ) : IsOpen (interior d) := by
  have h : interior d = (⋂ i : Fin d, {x : E d | 0 < x i}) ∩ {x | (∑ i, x i) < 1} := by ext; simp [interior]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem interior_positive (d : ℕ) : 0 < volume (interior d) := by
  apply (isOpen_interior d).measure_pos (volume : Measure (E d))
  refine ⟨fun _ => (d+1:ℝ)⁻¹, fun _ => by positivity, ?_⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← div_eq_mul_inv, div_lt_one (by positivity)]
  linarith

theorem interior_finite (d : ℕ) : volume (interior d) < ⊤ := by
  have inc : interior d ⊆ Set.Icc (0 : E d) 1 := by
    intro x ⟨pos,total⟩
    refine ⟨fun i => (pos i).le,fun i => ?_⟩
    exact (single_le_sum (fun j _ => (pos j).le) (mem_univ i)).trans total.le
  exact (measure_mono inc).trans_lt isCompact_Icc.measure_lt_top

def reference (d : ℕ) : Measure (E d) := (volume (interior d))⁻¹ • volume.restrict (interior d)
instance reference_probability (d : ℕ) : IsProbabilityMeasure (reference d) := by
  constructor
  rw [reference,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel (interior_positive d).ne' (interior_finite d).ne]

theorem ae_interior (d : ℕ) : ∀ᵐ x ∂reference d, x ∈ interior d :=
  Measure.ae_smul_measure (ae_restrict_mem (μ := volume) (isOpen_interior d).measurableSet) _

def bary {d : ℕ} (x : E d) : Fin (d+1) → ℝ :=
  Fin.lastCases (1-∑ i, x i) x

theorem bary_sum {d : ℕ} (x : E d) : ∑ j, bary x j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [bary]

theorem bary_pos {d : ℕ} {x : E d} (hx : x ∈ interior d) (i : Fin (d+1)) : 0 < bary x i := by
  cases i using Fin.lastCases with
  | last => simpa [bary] using sub_pos.mpr hx.2
  | cast i => simpa [bary] using hx.1 i

theorem continuous_bary {d : ℕ} (i : Fin (d+1)) : Continuous (fun x : E d => bary x i) := by
  cases i using Fin.lastCases with
  | last =>
    simp only [bary,Fin.lastCases_last]
    exact continuous_const.sub (continuous_finsetSum univ fun i _ => continuous_apply i)
  | cast i =>
    simp only [bary,Fin.lastCases_castSucc]
    exact continuous_apply i


def chart {d : ℕ} (c : Fin (d+1) → ℝ) (j : Fin (d+1)) (x : E d) : ℝ :=
  ∑ i, bary x i * c (i+j)

theorem chart_pos {d : ℕ} {c : Fin (d+1) → ℝ} (hc : ∀ i, 0 < c i) (j : Fin (d+1)) {x : E d}
    (hx : x ∈ interior d) : 0 < chart c j x :=
  sum_pos (fun i _ => mul_pos (bary_pos hx i) (hc _)) univ_nonempty

theorem chart_continuous {d : ℕ} (c : Fin (d+1) → ℝ) (j : Fin (d+1)) : Continuous (chart c j) :=
  continuous_finsetSum _ (fun i _ => (continuous_bary i).mul continuous_const)

theorem chart_integrable {d : ℕ} (c : Fin (d+1) → ℝ) (j : Fin (d+1)) :
    Integrable (chart c j) (reference d) := by
  apply Integrable.mono' (integrable_const (∑ i, |c (i+j)|)) (chart_continuous c j).aestronglyMeasurable
  filter_upwards [ae_interior d] with x hx
  apply (norm_sum_le _ _).trans
  refine sum_le_sum (fun i _ => ?_)
  have bound : bary x i ≤ 1 := by
    rw [← bary_sum x]; exact single_le_sum (fun t _ => (bary_pos hx t).le) (mem_univ i)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (bary_pos hx _),Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right bound (abs_nonneg _)).trans_eq (one_mul _)

theorem sum_charts {d : ℕ} (c : Fin (d+1) → ℝ) (x : E d) : (∑ j, chart c j x) = ∑ i, c i := by
  unfold chart
  rw [sum_comm]
  simp_rw [← mul_sum]
  have perm (i : Fin (d+1)) : (∑ j, c (i+j)) = ∑ j, c j :=
    Equiv.sum_comp (Equiv.addLeft i) c
  simp_rw [perm]
  rw [← sum_mul,bary_sum,one_mul]

end
end DistinctCycleLengths.V2K14Fixed.Simplex
