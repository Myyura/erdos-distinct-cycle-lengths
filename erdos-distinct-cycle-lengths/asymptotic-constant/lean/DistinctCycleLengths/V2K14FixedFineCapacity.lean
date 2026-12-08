module
public import DistinctCycleLengths.V2K14FixedFineMeasures
public import DistinctCycleLengths.V2K14FixedFineCatalogue

/-! The numerical and analytic comparison for the full-precision lower
endpoint. Its fixed inputs are directly checkable marginal upper bounds
on the coarse register and on the native signed polynomial intervals. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual MeasureTheory V2Completion
open scoped ENNReal

set_option maxRecDepth 8000

structure CoversFixed where
  coarse : CoversPhysicalLayer V2K14Fixed.fixedFamily.cycleMeasure fixedCharge
  fine : ∀ rp∈fineCatalogue, V2K14Fixed.fixedFamily.cycleMeasure.restrict (span rp.1) ≤ nativeMeasure rp.1 rp.2

private theorem project_rows {A B : Type} (xs : List (A × B)) (ys : List A)
    (eq : xs.map Prod.fst = ys) (P : A → Prop) (h : ∀ x∈xs,P x.1) : ∀y∈ys,P y := by
  subst ys
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact h x hx

private theorem entry_good (rp : Row × FineRow) (h : rp ∈ fineCatalogue) : rp.2.good rp.1 :=
  List.all_eq_true.mp fine_checks rp h

private theorem fine_entry (fixed : CoversFixed)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge)
    (rp : Row × FineRow) (hp : rp∈fineCatalogue) :
    V2K14.physical.cycleMeasure.restrict (span rp.1) + weight rp.1 ≤ volume.restrict (span rp.1) :=
  local_capacity rp.1 rp.2 (entry_good rp hp) moving (fixed.fine rp hp)

theorem occupied_envelope_of_fixed_profile (fixed : CoversFixed)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    V2K14.physical.cycleMeasure ≤ volume.withDensity occupiedEnvelope := by
  apply occupied_from_local V2K14.physical.cycleMeasure
  · calc
      _ ≤ capacityWindow.withDensity ledgerEnvelope := physical_le_ledger_of_cells fixed.coarse moving
      _ ≤ capacityWindow.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall ledgerEnvelope_le_one)
      _ = capacityWindow := withDensity_one
      _ ≤ volume := Measure.restrict_le_self
  · exact project_rows fineCatalogue certificate fine_layout
      (fun r => V2K14.physical.cycleMeasure.restrict (span r) + weight r ≤ volume.restrict (span r))
      (fine_entry fixed moving)

theorem proposition_7_1_of_fixed_profile (fixed : CoversFixed)
    (moving : CoversPhysicalLayer V2K14Moving.packing.cycleMeasure movingCharge) :
    (Ledger.target:ℝ) ≤ sharpCoefficient^2 ∧
      1.575237708669818346654938 < sharpCoefficient :=
  proposition_7_1_of_occupied_envelope (occupied_envelope_of_fixed_profile fixed moving)

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
