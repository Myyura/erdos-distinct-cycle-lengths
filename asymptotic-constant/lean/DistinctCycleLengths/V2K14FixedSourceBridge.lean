module
public import DistinctCycleLengths.V2K14FixedRowSum
public import DistinctCycleLengths.V2K14FixedSourceLaws
public import DistinctCycleLengths.V2K14FixedFineCapacity
public import DistinctCycleLengths.V2K14PhysicalWindow

/-! It suffices to compare each physical graph law with the native spans
of its own source row. The global sweep, the exact coarse register and
the fine Bernstein comparisons then recover the full-precision endpoint. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual MeasureTheory Finset V2Completion
open scoped ENNReal

theorem bounds_from_source_rows (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (size : s.knots=n+1) (valid : s.Valid)
    (checks : ∀j<n,rawOK s cap j) (signs : ∀i<s.count,pieceOK s i)
    (matchCap : ∀i : CellIndex, fixedCharge i = ENNReal.ofReal ((cap i.val:ℝ)/10^23))
    (links : ∀p∈fineCatalogue, ∃ j,linked s p.1 p.2 j)
    (rows : ∀ r : Fin 969, V2K14Fixed.sourceCycleMeasure r ≤ s.rowMeasure r n) :
    CoversFixed := by
  have dom : V2K14Fixed.fixedFamily.cycleMeasure ≤ s.envelope n := calc
    _ = ∑ r : Fin 969,V2K14Fixed.sourceCycleMeasure r := V2K14Fixed.fixed_source_sum
    _ ≤ ∑ r : Fin 969,s.rowMeasure r n := sum_le_sum fun r _ => rows r
    _ = _ := row_measures s n cap size valid checks signs
  refine ⟨⟨Window.fixed_window,?_⟩,?_⟩
  · intro i
    rw [matchCap]
    exact (Measure.restrict_mono_measure dom (gridCell i)).trans (envelope_coarse s n cap checks i)
  · intro rp hr
    obtain ⟨j,hj⟩ := links rp hr
    exact (Measure.restrict_mono_measure dom (span rp.1)).trans_eq
      (envelope_fine s n cap size checks rp.1 rp.2 j hj)

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
