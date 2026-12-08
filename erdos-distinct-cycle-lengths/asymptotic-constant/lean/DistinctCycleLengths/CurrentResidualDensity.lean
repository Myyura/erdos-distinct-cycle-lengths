module
public import DistinctCycleLengths.CurrentResidualPacking

/-! The residual certificate gives an explicit Borel upper envelope for
the cycle measure needed by Proposition 7.1. The Bernstein pieces are
disjoint and bounded by one, including at their open endpoints. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentResidual
open V2Completion Set MeasureTheory
open scoped ENNReal
noncomputable section

def rowDensity (r : Row) : ℝ → ℝ≥0∞ :=
  (span r).indicator (fun t => ENNReal.ofReal ((piece r).density t))

def totalDensity : List Row → ℝ → ℝ≥0∞
  | [] => 0
  | r::rs => rowDensity r + totalDensity rs

private theorem row_measurable (r : Row) : Measurable (rowDensity r) := by
  apply Measurable.indicator _ measurableSet_Ioo
  unfold QuadPiece.density
  fun_prop

theorem total_measurable (ps : List Row) : Measurable (totalDensity ps) := by
  induction ps with
  | nil => exact measurable_zero
  | cons r rs ih => exact (row_measurable r).add ih

private theorem weight_density (r : Row) : weight r = volume.withDensity (rowDensity r) := by
  exact (withDensity_indicator (show MeasurableSet (span r) from measurableSet_Ioo) _).symm

theorem remainder_density (rs : List Row) : remainder rs = volume.withDensity (totalDensity rs) := by
  induction rs with
  | nil => simp [remainder,totalDensity]
  | cons r rs ih =>
    rw [remainder,totalDensity,weight_density,ih,withDensity_add_left (row_measurable r)]

private theorem row_le_one (r : Row) (controls : r.left ≤ scale ∧ r.middle ≤ scale ∧ r.right ≤ scale)
    (t : ℝ) : rowDensity r t ≤ 1 := by
  by_cases mem : t ∈ span r
  · rw [rowDensity,indicator_of_mem mem,ENNReal.ofReal_le_one,bernstein_density]
    have s : (0:ℝ)<scale := by norm_num [scale]
    have ll := sub_nonneg.mpr mem.1.le
    have hh := sub_nonneg.mpr mem.2.le
    have p : 0<((upper r:ℝ)-(lower r:ℝ))^2 := sq_pos_of_pos (sub_pos.mpr (mem.1.trans mem.2))
    have c₀ : (r.left:ℝ)/scale ≤ 1 := (div_le_one s).mpr (by exact_mod_cast controls.1)
    have c₁ : (r.middle:ℝ)/scale ≤ 1 := (div_le_one s).mpr (by exact_mod_cast controls.2.1)
    have c₂ : (r.right:ℝ)/scale ≤ 1 := (div_le_one s).mpr (by exact_mod_cast controls.2.2)
    apply (div_le_one p).mpr
    nlinarith only [mul_le_mul_of_nonneg_right c₀ (sq_nonneg ((upper r:ℝ)-t)),
      mul_le_mul_of_nonneg_right c₁ (mul_nonneg hh ll),
      mul_le_mul_of_nonneg_right c₂ (sq_nonneg (t-(lower r:ℝ)))]
  · simp [rowDensity,indicator_of_notMem mem]

private theorem scaled_le {i j : ℕ} (ij : i ≤ j) :
    (i:ℝ)/scale ≤ (j:ℝ)/scale :=
  div_le_div_of_nonneg_right (by exact_mod_cast ij) (by positivity)

private theorem ordered_density (rs : List Row) {first last : ℕ}
    (order : orderedCheck first rs last = true) (valid : rs.all (fun r => decide r.Valid) = true)
    (t : ℝ) : totalDensity rs t ≤ 1 ∧ (t ≤ (first:ℝ)/scale → totalDensity rs t = 0) := by
  induction rs generalizing first with
  | nil => simp [totalDensity]
  | cons r rs ih =>
    simp only [orderedCheck,Bool.and_eq_true,decide_eq_true_eq] at order
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    have tail := ih order.2 valid.2
    have start : (first:ℝ)/scale ≤ (lower r:ℝ) := by simpa [lower] using scaled_le order.1.1
    have stop : (first:ℝ)/scale ≤ (r.hi:ℝ)/scale := scaled_le (order.1.1.trans valid.1.1.le)
    constructor
    · by_cases mem : t ∈ span r
      · have hz := tail.2 (by simpa [upper] using mem.2.le)
        simpa [totalDensity,Pi.add_apply,hz] using row_le_one r order.1.2 t
      · simpa [totalDensity,Pi.add_apply,rowDensity,indicator_of_notMem mem] using tail.1
    · intro h
      have off : t ∉ span r := fun inside => not_lt_of_ge (h.trans start) inside.1
      simp [totalDensity,Pi.add_apply,rowDensity,indicator_of_notMem off,tail.2 (h.trans stop)]

theorem total_le_one (t : ℝ) : totalDensity certificate t ≤ 1 :=
  (ordered_density _ ordered_certificate valid_certificate t).1

def occupiedEnvelope (t : ℝ) : ℝ≥0∞ := 1 - totalDensity certificate t

theorem occupied_measurable : Measurable occupiedEnvelope :=
  measurable_const.sub (total_measurable _)

theorem budget_identity :
    volume.withDensity occupiedEnvelope + remainder certificate = volume := by
  rw [remainder_density,← withDensity_add_left occupied_measurable]
  have eq : occupiedEnvelope + totalDensity certificate = 1 := by
    funext x
    exact tsub_add_cancel_of_le (total_le_one x)
  rw [eq,withDensity_one]

theorem proposition_7_1_of_occupied_envelope
    (cover : V2K14.physical.cycleMeasure ≤ volume.withDensity occupiedEnvelope) :
    (V2K14.Ledger.target:ℝ) ≤ sharpCoefficient^2 ∧
      1.575237708669818346654938 < sharpCoefficient :=
  proposition_7_1_of_physical_capacity ((add_le_add_left cover _).trans_eq budget_identity)

end
end DistinctCycleLengths.CurrentResidual
