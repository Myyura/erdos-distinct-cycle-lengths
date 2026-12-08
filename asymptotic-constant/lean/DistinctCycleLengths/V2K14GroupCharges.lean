module
public import DistinctCycleLengths.V2K14ChargeSweep
public import DistinctCycleLengths.V2K14MovingHistogramCore

/-! The moving verification script rounds once for all labelled cycles
of one row that share an unordered endpoint pair. This comparison uses
the same multiplicity before taking the ceiling in units of 10⁻²³. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open V2K14Fixed MetricFamily MeasureTheory Finset V2MaskGraph

def canonicalSlots (ab : ℕ × ℕ) := (min ab.1 ab.2, max ab.1 ab.2)

private theorem slotHeight_canonical (w : ℚ) (ab : ℕ × ℕ) (i : ℕ) :
    slotHeight w (canonicalSlots ab) i = slotHeight w ab i := by
  obtain ⟨a,b⟩ := ab
  by_cases le : a≤b
  · simp [canonicalSlots,min_eq_left le,max_eq_right le]
  · have ba := (Nat.not_le.mp le).le
    simp [canonicalSlots,min_eq_right ba,max_eq_left ba,slotHeight,activeSlot,
      min_eq_left ba,max_eq_right ba,abs_sub_comm (a:ℚ) b]

def SlotGroup.expanded (g : SlotGroup) := List.replicate g.copies (canonicalSlots g.ends)

def SlotGroup.billed (w : ℚ) (g : SlotGroup) : BilledBand :=
  ⟨g.ends, ⌈(scale:ℚ)*g.copies*w / (stepQ * |(g.ends.2:ℚ)-g.ends.1|)⌉⟩

def grouped (xs : List (ℕ × ℕ)) (gs : List SlotGroup) : Prop :=
  (xs.map canonicalSlots).Perm (gs.flatMap SlotGroup.expanded)

private theorem expanded_bound (w : ℚ) (g : SlotGroup) (i : ℕ) :
    (scale:ℚ) * (g.expanded.map (fun p => slotHeight w p i)).sum ≤ ((g.billed w).live i:ℚ) := by
  simp only [SlotGroup.expanded,List.map_replicate,List.sum_replicate,nsmul_eq_mul,slotHeight_canonical]
  by_cases h : activeSlot g.ends i
  · simp only [SlotGroup.billed,BilledBand.live,h,ite_true,slotHeight]
    calc
      _ = (scale:ℚ)*g.copies*w/(stepQ*|(g.ends.2:ℚ)-g.ends.1|) := by ring
      _ ≤ _ := Int.le_ceil _
  · simp [SlotGroup.billed,BilledBand.live,h,slotHeight]

private theorem grouped_bound (w : ℚ) (xs : List (ℕ × ℕ)) (gs : List SlotGroup) (h : grouped xs gs) (i : ℕ) :
    (scale:ℚ) * (xs.map (fun p => slotHeight w p i)).sum ≤
      (((gs.map (SlotGroup.billed w)).map (fun b => b.live i)).sum:ℤ) := by
  have perm := (h.map (fun p => slotHeight w p i)).sum_eq
  simp only [List.map_map,Function.comp_def,slotHeight_canonical] at perm
  rw [perm]
  clear h perm
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add,Int.cast_add]
    exact add_le_add (expanded_bound w g i) ih

structure RowHistogram where
  mass : ℚ
  endpoints : List (ℕ × ℕ)
  groups : List SlotGroup

def RowHistogram.exactHeight (r : RowHistogram) (i : ℕ) : ℚ :=
  (r.endpoints.map (fun ab => slotHeight r.mass ab i)).sum

def RowHistogram.bills (r : RowHistogram) := r.groups.map (SlotGroup.billed r.mass)

theorem histogram_bound (rs : List RowHistogram) (counts : ∀ r ∈ rs, grouped r.endpoints r.groups) (i : ℕ) :
    (scale:ℚ) * (rs.map (fun r => r.exactHeight i)).sum ≤
      ((((rs.flatMap RowHistogram.bills).map (fun b => b.live i)).sum:ℤ):ℚ) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,List.flatMap_cons,List.map_append,List.sum_append,Int.cast_add]
    exact add_le_add (grouped_bound r.mass r.endpoints r.groups (counts r List.mem_cons_self) i)
      (ih fun x h => counts x (List.mem_cons_of_mem _ h))

theorem rounded_sweep_dominates (rs : List RowHistogram)
    (counts : ∀ r ∈ rs, grouped r.endpoints r.groups)
    (sweep : checkEvents (eventIndex (rs.flatMap RowHistogram.bills)) 0 cells) (i : CellIndex) :
    (rs.map (fun r => r.exactHeight i.val)).sum ≤ movingRegister i := by
  have b := histogram_bound rs counts i.val
  rw [billed_register _ sweep i] at b
  unfold movingRegister
  exact (le_div_iff₀ (by norm_num [scale] : 0<(scale:ℚ))).mpr ((mul_comm ..).trans_le b)

end DistinctCycleLengths.V2K14.Ledger
