module
public import DistinctCycleLengths.CurrentLedgerPartition
public import DistinctCycleLengths.CurrentLedgerLimits
public import DistinctCycleLengths.CurrentShortCertificate

/-! The two physical layers of K14 can be checked separately. Each fixed
charge is the scale less the stored residual, and each moving charge is
the sum of the entry and exit events through the current cell. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open Set Finset MeasureTheory V2Completion
open scoped ENNReal
noncomputable section

/-- Fixed residual and moving running load on the requested cell. -/
def layerEntries (x : ℤ) : List (ℤ × ℤ) → ℕ → ℤ × ℤ
  | [],_ => (scale,0)
  | (d,c)::_,0 => (c,x+d)
  | (d,_)::cs,i+1 => layerEntries (x+d) cs i

/-- In a cell whose stored pair is (d,c), c is its fixed residual and
the moving load includes d as well as all earlier events. -/
theorem entries_after_prefix (x d c : ℤ) (pre post : List (ℤ × ℤ)) :
    layerEntries x (pre++(d,c)::post) pre.length = (c,x+(pre.map Prod.fst).sum+d) := by
  induction pre generalizing x with
  | nil => simp [layerEntries]
  | cons row pre ih =>
    obtain ⟨a,b⟩ := row
    simp [layerEntries,ih,add_assoc]

private theorem entries_sum (x : ℤ) (cs : List (ℤ × ℤ)) (i : ℕ) :
    scale-(layerEntries x cs i).1+(layerEntries x cs i).2 = ceilingAt x cs i := by
  induction cs generalizing x i with
  | nil => simp [layerEntries,ceilingAt]
  | cons row cs ih =>
    obtain ⟨d,c⟩ := row
    cases i with
    | zero => simp only [layerEntries,ceilingAt]; ring
    | succ i => exact ih _ i

private theorem entries_bounds {x y : ℤ} {cs : List (ℤ × ℤ)} (ok : Scan x cs y)
    (bound : cs.all (fun p => decide (p.2 ≤ 10^23)) = true) (i : ℕ) :
    (layerEntries x cs i).1 ≤ scale ∧ 0 ≤ (layerEntries x cs i).2 := by
  induction cs generalizing x i with
  | nil => simp [layerEntries]
  | cons row cs ih =>
    obtain ⟨d,c⟩ := row
    unfold Scan at ok
    simp only [scan] at ok
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at bound
    split at ok <;> rename_i h
    · cases i with
      | zero => exact ⟨bound.1,h.1⟩
      | succ i => exact ih ok bound.2 i
    · contradiction

def fixedCharge (i : CellIndex) : ℝ≥0∞ :=
  ENNReal.ofReal (((scale-(layerEntries 0 cells i.val).1:ℤ):ℝ)/scale)
def movingCharge (i : CellIndex) : ℝ≥0∞ :=
  ENNReal.ofReal (((layerEntries 0 cells i.val).2:ℝ)/scale)

theorem combined_charge (i : CellIndex) : fixedCharge i + movingCharge i = cellCeiling i := by
  obtain ⟨c,m⟩ := entries_bounds combined_cells cell_residual_le i.val
  have s : 0 ≤ (scale:ℝ) := by norm_num [scale]
  have a : 0 ≤ ((scale-(layerEntries 0 cells i.val).1:ℤ):ℝ) := by exact_mod_cast sub_nonneg.mpr c
  have b : 0 ≤ ((layerEntries 0 cells i.val).2:ℝ) := by exact_mod_cast m
  rw [fixedCharge,movingCharge,cellCeiling,← ENNReal.ofReal_add (div_nonneg a s) (div_nonneg b s),
    ← add_div,← Int.cast_add,entries_sum]

/-- Bounds on each whole measured cell include every Borel subset of
the cell. The support clause excludes mass beyond the two extremities. -/
def CoversPhysicalLayer (ν : Measure ℝ) (p : CellIndex → ℝ≥0∞) : Prop :=
  (∀ᵐ t ∂ν, t∈Set.Icc 0 maxLength) ∧
    ∀ i, ν.restrict (gridCell i) ≤ p i • volume.restrict (gridCell i)

private theorem dominated_on_window (σ target : Measure ℝ)
    (supp : ∀ᵐ t ∂σ, t∈Set.Icc 0 maxLength)
    (each : ∀ i, σ.restrict (gridCell i) ≤ target.restrict (gridCell i)) : σ ≤ target := by
  have total : σ.restrict (Set.Icc 0 maxLength) ≤ target.restrict (Set.Icc 0 maxLength) := by
    rw [← grid_cover,Measure.restrict_iUnion grid_disjoint grid_measurable,
      Measure.restrict_iUnion grid_disjoint grid_measurable]
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.sum_apply _ hs,Measure.sum_apply _ hs]
    exact ENNReal.tsum_le_tsum (fun i => each i s)
  calc
    σ = σ.restrict (Set.Icc 0 maxLength) := (Measure.restrict_eq_self_of_ae_mem supp).symm
    _ ≤ target.restrict (Set.Icc 0 maxLength) := total
    _ ≤ target := Measure.restrict_le_self

/-- The moving register alone bounds the moving measure on the full line. -/
theorem moving_le_volume (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    V2K14Moving.packing.cycleMeasure ≤ volume := by
  have envelope : V2K14Moving.packing.cycleMeasure ≤ capacityWindow.withDensity ledgerEnvelope := by
    apply dominated_on_window _ _ moving.1
    intro i
    rw [envelope_on_cell,← combined_charge]
    exact (moving.2 i).trans (by
      rw [add_smul]
      exact le_add_of_nonneg_left (Measure.zero_le _))
  calc
    _ ≤ capacityWindow.withDensity ledgerEnvelope := envelope
    _ ≤ capacityWindow.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall ledgerEnvelope_le_one)
    _ = capacityWindow := withDensity_one
    _ ≤ volume := Measure.restrict_le_self

theorem physical_le_ledger_of_cells
    (fixed : CoversPhysicalLayer V2K14Fixed.fixedFamily.cycleMeasure fixedCharge)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity ledgerEnvelope := by
  apply dominated_on_window
  · rw [V2K14.physical_cycle_measure,ae_add_measure_iff]
    exact ⟨fixed.1,moving.1⟩
  · intro i
    rw [V2K14.physical_cycle_measure,Measure.restrict_add]
    have sum := add_le_add (fixed.2 i) (moving.2 i)
    rw [← add_smul,combined_charge,← envelope_on_cell] at sum
    exact sum

/-- The four-decimal lower bound now requires the two physical-layer
checks with exactly the charges from the original register. -/
theorem coefficient_gt_15752_of_cells
    (fixed : CoversPhysicalLayer V2K14Fixed.fixedFamily.cycleMeasure fixedCharge)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    (1.5752:ℝ) < sharpCoefficient :=
  Short.coefficient_gt_15752 (physical_le_ledger_of_cells fixed moving)

end
end DistinctCycleLengths.V2K14.Ledger
