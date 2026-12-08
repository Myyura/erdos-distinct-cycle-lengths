module
public import DistinctCycleLengths.CurrentLedgerPartition
public import DistinctCycleLengths.V2MaskSums

/-! A band whose endpoints belong to the coarse lattice has constant
Lebesgue density on every measured cell, including the last closed cell. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open V2K14Fixed MetricFamily Mesh V2MaskGraph V2Completion MeasureTheory Set Finset
open scoped ENNReal

def stepQ : ℚ := 33323/16000000

def activeSlot (ab : ℕ × ℕ) (i : ℕ) : Prop := min ab.1 ab.2 ≤ i ∧ i < max ab.1 ab.2

instance (ab : ℕ × ℕ) (i : ℕ) : Decidable (activeSlot ab i) := by unfold activeSlot; infer_instance

/-- Exact rational charge of a uniform band, symmetric in its endpoints. -/
def slotHeight (w : ℚ) (ab : ℕ × ℕ) (i : ℕ) : ℚ :=
  if activeSlot ab i then w / (stepQ * |(ab.2:ℚ) - ab.1|) else 0

def toSlots (r : AffineRow) (ab : ℕ × ℕ) : ℕ × ℕ :=
  ((320/r.edgeDen)*ab.1, (320/r.edgeDen)*ab.2)

def rowMass (r : AffineRow) : ℚ := (33323/50000 : ℚ)*r.massNum/r.massDen

def maskHeight (r : AffineRow) (w i : ℕ) : ℚ :=
  slotHeight (rowMass r) (toSlots r (endpointPair r w)) i

theorem slotHeight_nonneg {w : ℚ} (hw : 0 ≤ w) (ab : ℕ × ℕ) (i : ℕ) : 0 ≤ slotHeight w ab i := by
  unfold slotHeight
  split <;> first | positivity | exact div_nonneg hw (mul_nonneg (by norm_num [stepQ]) (abs_nonneg _))

private theorem edge_tick (a : ℕ) : leftEdge a = tick*(a:ℝ) := by
  unfold leftEdge tick cellWidth
  ring

private theorem cell_interior (i : CellIndex) :
    ∀ᵐ t ∂volume.restrict (gridCell i), leftEdge i < t ∧ t < leftEdge (i.val+1) := by
  filter_upwards [ae_restrict_mem (μ:=volume) (grid_measurable i),
    ae_restrict_of_ae (Measure.ae_ne volume (leftEdge i.val)),
    ae_restrict_of_ae (Measure.ae_ne volume (leftEdge (i.val+1)))] with t ht h₀ h₁
  unfold gridCell at ht
  split at ht
  · exact ⟨lt_of_le_of_ne ht.1 h₀.symm,lt_of_le_of_ne ht.2 h₁⟩
  · exact ⟨lt_of_le_of_ne ht.1 h₀.symm,ht.2⟩

private theorem length_band_cell (ab : ℕ × ℕ) (i : CellIndex) :
    let s := Ioo (leftEdge (min ab.1 ab.2)) (leftEdge (max ab.1 ab.2))
    (volume.restrict s).restrict (gridCell i) =
      if activeSlot ab i.val then volume.restrict (gridCell i) else 0 := by
  dsimp only
  rw [Measure.restrict_comm (grid_measurable i)]
  split_ifs with h
  · apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [cell_interior i] with t ht
    exact ⟨(leftEdge_mono h.1).trans_lt ht.1,ht.2.trans_le (leftEdge_mono h.2)⟩
  · apply Measure.restrict_eq_zero.mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [cell_interior i] with t ht inside
    apply h
    constructor
    · by_contra! behind
      exact (not_lt_of_ge ((leftEdge_mono behind).trans inside.1.le)) ht.2
    · by_contra! past
      exact (not_lt_of_ge ((leftEdge_mono past).trans ht.1.le)) inside.2

theorem slot_charge (w : ℚ) (hw : 0 ≤ w) (ab : ℕ × ℕ) (i : CellIndex) :
    (Mixture.band w ab.1 ab.2).restrict (gridCell i) =
      ENNReal.ofReal (slotHeight w ab i.val:ℝ) • volume.restrict (gridCell i) := by
  have tpos : 0 < tick := by norm_num [tick]
  have mono : Monotone (fun a : ℕ => tick*(a:ℝ)) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) tpos.le
  have coeff : ENNReal.ofReal (w:ℝ) * ENNReal.ofReal |(tick*(ab.2:ℝ)-tick*(ab.1:ℝ))⁻¹| =
      ENNReal.ofReal ((w/(stepQ * |(ab.2:ℚ)-ab.1|):ℚ):ℝ) := by
    rw [← ENNReal.ofReal_mul (by exact_mod_cast hw),← mul_sub,abs_inv,abs_mul,abs_of_pos tpos]
    push_cast
    norm_num [stepQ,tick,div_eq_mul_inv]
  unfold Mixture.band V2Affine.intervalLaw
  push_cast
  rw [← mono.map_min,← mono.map_max,← edge_tick (min ab.1 ab.2),← edge_tick (max ab.1 ab.2),Measure.restrict_smul,Measure.restrict_smul,
    length_band_cell ab i]
  by_cases h : activeSlot ab i.val
  · simp only [h,ite_true,smul_smul,coeff,slotHeight]
  · simp [h,slotHeight]

private theorem mass_cast (r : AffineRow) : (rowMass r:ℝ) = r.weight := by
  unfold rowMass AffineRow.weight AffineRow.scale
  push_cast
  rfl

theorem integerBand_cell (r : AffineRow) (lattice : r.edgeDen ∣ 320)
    (ab : ℕ × ℕ) (ne : ab.1 ≠ ab.2) (i : CellIndex) :
    (integerBand r ab).restrict (gridCell i) =
      ENNReal.ofReal (slotHeight (rowMass r) (toSlots r ab) i.val:ℝ) • volume.restrict (gridCell i) := by
  have den : r.edgeDen ≠ 0 := by rintro f; rw [f] at lattice; norm_num at lattice
  have scale (a : ℕ) : AffineRow.scale*a/r.edgeDen = tick*((320/r.edgeDen)*a:ℕ) := by
    have val : ((320/r.edgeDen:ℕ):ℝ)*r.edgeDen = 320 := by exact_mod_cast Nat.div_mul_cancel lattice
    apply (div_eq_iff (Nat.cast_ne_zero.mpr den)).mpr
    push_cast
    unfold AffineRow.scale tick
    linear_combination -(33323/16000000)*(a:ℝ)*val
  have m : 0 ≤ rowMass r := by unfold rowMass; positivity
  have eq : integerBand r ab = Mixture.band (rowMass r) (toSlots r ab).1 (toSlots r ab).2 := by
    simp only [integerBand,ne,ite_false,Mixture.band,mass_cast,toSlots]
    push_cast
    rw [scale,scale]
    push_cast
    rfl
  rw [eq,slot_charge _ m]

end DistinctCycleLengths.V2K14.Ledger
