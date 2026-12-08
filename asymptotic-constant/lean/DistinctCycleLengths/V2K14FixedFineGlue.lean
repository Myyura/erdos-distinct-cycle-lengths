module
public import DistinctCycleLengths.CurrentResidualDensity

/-! On the gaps left by inward rounding it suffices to know unit capacity.
On each retained interval, add its own residual Bernstein measure. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentResidual
open MeasureTheory Set
open scoped ENNReal

private theorem after_start {first last : ℕ} (rs : List Row)
    (order : orderedCheck first rs last) (valid : rs.all (fun r => decide r.Valid)) :
    ∀ r∈rs, first≤r.lo := by
  induction rs generalizing first with
  | nil => simp
  | cons p ps ih =>
    simp only [orderedCheck,Bool.and_eq_true,decide_eq_true_eq] at order
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    intro r mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact order.1.1
    · exact order.1.1.trans (valid.1.1.le.trans (ih order.2 valid.2 r h))

private theorem separate {p q : Row} (order : p.hi ≤ q.lo) : (weight p).restrict (span q) = 0 := by
  apply Measure.restrict_eq_zero.mpr
  have off : ∀ᵐ t ∂weight p, t ∉ span q := (support p).mono fun t h hq => by
    have le : (upper p:ℝ) ≤ lower q := by
      unfold upper lower
      push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast order) (by positivity)
    exact (not_lt_of_ge (h.2.le.trans le)) hq.1
  have eq : {t | ¬t ∉ span q} = span q := by ext t; simp
  exact eq ▸ (ae_iff.mp off)

private theorem add_local (ν : Measure ℝ) (r : Row) (bound : ν ≤ volume)
    (h : ν.restrict (span r) + weight r ≤ volume.restrict (span r)) : ν + weight r ≤ volume := by
  have hm : MeasurableSet (span r) := measurableSet_Ioo
  calc
    ν+weight r = (ν.restrict (span r)+weight r)+ν.restrict (span r)ᶜ := by
      rw [add_right_comm,Measure.restrict_add_restrict_compl hm]
    _ ≤ volume.restrict (span r)+volume.restrict (span r)ᶜ :=
      add_le_add h (Measure.restrict_mono_measure bound _)
    _ = volume := Measure.restrict_add_restrict_compl hm

theorem capacity_from_local (ν : Measure ℝ) (base : ν ≤ volume) (rs : List Row)
    {start stop : ℕ} (order : orderedCheck start rs stop) (valid : rs.all (fun r => decide r.Valid))
    (h : ∀ r∈rs, ν.restrict (span r)+weight r ≤ volume.restrict (span r)) :
    ν + remainder rs ≤ volume := by
  induction rs generalizing ν start with
  | nil => simpa [remainder] using base
  | cons r rs ih =>
    simp only [orderedCheck,Bool.and_eq_true,decide_eq_true_eq] at order
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    rw [remainder,← add_assoc]
    apply ih (ν+weight r) (add_local ν r base (h _ List.mem_cons_self)) order.2 valid.2
    intro q hq
    have separateAfter := separate (after_start rs order.2 valid.2 q hq)
    rw [Measure.restrict_add,separateAfter,add_zero]
    exact h q (List.mem_cons_of_mem _ hq)

theorem occupied_from_local (ν : Measure ℝ) (base : ν ≤ volume)
    (h : ∀ r∈certificate, ν.restrict (span r)+weight r ≤ volume.restrict (span r)) :
    ν ≤ volume.withDensity occupiedEnvelope := by
  have cap := capacity_from_local ν base certificate ordered_certificate valid_certificate h
  rw [← budget_identity] at cap
  let _ := (budget certificate valid_certificate).finite
  intro A
  exact ENNReal.le_of_add_le_add_right (measure_ne_top (remainder certificate) A) (cap A)

end DistinctCycleLengths.CurrentResidual
