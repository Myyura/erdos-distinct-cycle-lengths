module
public import DistinctCycleLengths.V2K14TetraPacking

/-! Every prescribed tetrahedron cycle lies beyond the open short reservoir. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Tetra
open MeasureTheory Finset Set
open scoped ENNReal Classical

private theorem ends : rows.all (fun r => decide (∀ i : Fin 7, 645 ≤ r.lo[i] ∧ 645 ≤ r.hi[i])) := by
  decide +kernel

theorem reservoir_zero : packing.cycleMeasure (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  rw [packing_cycle_measure,Measure.finsetSum_apply]
  apply sum_eq_zero
  intro i _
  rw [Measure.finsetSum_apply]
  apply sum_eq_zero
  intro k _
  have hit := of_decide_eq_true (List.all_eq_true.mp ends rows[i] (List.getElem_mem ..))
  obtain ⟨a,b⟩ := hit k
  have scaled (l : ℕ) (hl : 645 ≤ l) : 4/3+1/100 ≤ tick*((l:ℚ):ℝ) := by
    have hh : (645:ℝ) ≤ l := by exact_mod_cast hl
    push_cast
    unfold tick
    linarith
  have lo := scaled _ a
  have hi := scaled _ b
  have empty : Set.Ioo (4/3:ℝ) (4/3+1/100) ∩
      Set.Ioo (min (tick*((rows[i].lo[k]:ℚ):ℝ)) (tick*((rows[i].hi[k]:ℚ):ℝ)))
        (max (tick*((rows[i].lo[k]:ℚ):ℝ)) (tick*((rows[i].hi[k]:ℚ):ℝ))) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun t h => (not_lt_of_ge (le_min lo hi)) (h.2.1.trans h.1.2)
  unfold Mixture.band V2Affine.intervalLaw
  simp only [Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,empty,measure_empty,smul_zero]

end DistinctCycleLengths.V2K14.Tetra
