module
public import DistinctCycleLengths.V2K14FixedFineBounds

/-! Comparison of three Borel measures on one fine interval. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual Set MeasureTheory V2Completion
open scoped ENNReal
noncomputable section

def nativeMeasure (r : Row) (p : FineRow) :=
  (volume.restrict (span r)).withDensity (fun t => ENNReal.ofReal (p.native t))

theorem local_measures (r : Row) (p : FineRow) (ok : p.good r)
    (fixed moving : Measure ℝ) (fixedBound : fixed ≤ nativeMeasure r p)
    (movingBound : moving ≤ ENNReal.ofReal (loadValue p) • volume.restrict (span r)) :
    fixed + moving + weight r ≤ volume.restrict (span r) := by
  refine (add_le_add (add_le_add fixedBound movingBound) (le_refl (weight r))).trans ?_
  let μ := volume.restrict (span r)
  let F := fun t => ENNReal.ofReal (p.native t)
  let M := fun _ : ℝ => ENNReal.ofReal (loadValue p)
  let R := fun t => ENNReal.ofReal ((piece r).density t)
  have meas : Measurable F := by unfold F FineRow.native; fun_prop
  change μ.withDensity F + ENNReal.ofReal (loadValue p) • μ + μ.withDensity R ≤ μ
  rw [← withDensity_const]
  change μ.withDensity F + μ.withDensity M + μ.withDensity R ≤ μ
  rw [← withDensity_add_left meas,← withDensity_add_left (meas.add measurable_const)]
  calc
    _ ≤ μ.withDensity 1 := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (span r) from measurableSet_Ioo)] with t ht
      change ENNReal.ofReal (p.native t) + ENNReal.ofReal (loadValue p) + ENNReal.ofReal ((piece r).density t) ≤ 1
      rw [native_eq_upper r p ht]
      have cap := fine_capacity r p ok ht
      have mov : 0 ≤ loadValue p := by unfold loadValue; positivity
      rw [← ENNReal.ofReal_add cap.1 mov,← ENNReal.ofReal_add (add_nonneg cap.1 mov) (density_nonneg r ht)]
      exact ENNReal.ofReal_le_one.mpr cap.2
    _ = μ := withDensity_one

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile
