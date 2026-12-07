module
public import DistinctCycleLengths.V2K14Six
public import DistinctCycleLengths.V2K14Density
public import DistinctCycleLengths.V2K14SixSweep

/-! Unit capacity for the 316 six-edge rows as a genuine metric packing. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate MeasureTheory
open scoped ENNReal Classical

private theorem sum_mono {A : Type*} (xs : List A) (f g : A → Measure ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem row_upper (r : SixRow) (hr : r.valid = true) :
    (cycles.map r.band).sum ≤ ((cycles.map r.upper).map upperMeasure).sum := by
  simp only [List.map_map, Function.comp_def]
  apply sum_mono
  intro s hs
  simp only [SixRow.valid, Bool.and_eq_true] at hr
  exact band_le _ (by simpa using List.all_eq_true.mp hr.2 s hs)

private theorem total_upper (rs : List SixRow) (hr : ∀ r ∈ rs, r.valid = true) :
    (rs.map (fun r => (cycles.map r.band).sum)).sum ≤ ((upperBands rs).map upperMeasure).sum := by
  induction rs with
  | nil => simp [upperBands]
  | cons r rs ih =>
    unfold upperBands
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    exact add_le_add (row_upper r (hr r (by simp))) (ih (fun u hu => hr u (List.mem_cons_of_mem r hu)))

theorem capacity : packing.cycleMeasure ≤ volume := by
  rw [cycle_measure]
  exact (total_upper rows row_valid).trans (upper_budget (upperBands rows) height_le)

end DistinctCycleLengths.V2K14
