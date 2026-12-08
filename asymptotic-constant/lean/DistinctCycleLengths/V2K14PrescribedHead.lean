module
public import DistinctCycleLengths.V2K14FixedPrescribed

/-! Reservoir separation of the two fixed prescribed-spectrum graph laws. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Prescribed
open Finset MetricFamily MeasureTheory Set
open scoped ENNReal Classical

private theorem band_zero (w a b : ℚ) (ha : 645 ≤ a) (hb : 645 ≤ b) :
    Mixture.band w a b (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  have low (x : ℚ) (hx : 645 ≤ x) : 4/3+1/100 ≤ tick*(x:ℝ) := by
    have h : (645:ℝ) ≤ x := by exact_mod_cast hx
    unfold tick
    linarith
  have empty : Set.Ioo (4/3:ℝ) (4/3+1/100) ∩
     Set.Ioo (min (tick*a) (tick*b)) (max (tick*a) (tick*b)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun y h => (not_lt_of_ge (le_min (low a ha) (low b hb))) (h.2.1.trans h.1.2)
  unfold Mixture.band V2Affine.intervalLaw
  simp only [Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo,empty,measure_empty,smul_zero]

private theorem clear {m n : ℕ} (r : Row m n) (bands : List (Finset (Fin m) × ℚ × ℚ))
    (complete : Mesh.cycles r.graph = (bands.map Prod.fst).toFinset)
    (marginal : ∀ p ∈ bands, r.law.map (lengthOn p.1) = Mixture.band r.mass p.2.1 p.2.2)
    (checked : bands.all fun p => decide (645 ≤ p.2.1 ∧ 645 ≤ p.2.2)) :
    (∑ C ∈ Mesh.cycles r.graph, r.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 := by
  rw [Measure.finsetSum_apply]
  refine sum_eq_zero fun C hC => ?_
  rw [complete,List.mem_toFinset,List.mem_map] at hC
  obtain ⟨p,hp,rfl⟩ := hC
  have bounds := of_decide_eq_true (List.all_eq_true.mp checked p hp)
  rw [marginal p hp]
  exact band_zero _ _ _ bounds.1 bounds.2

theorem k33_head :
    (∑ C ∈ Mesh.cycles k33.graph, k33.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 :=
  clear k33 k33Bands k33_all_cycles (fun _ hp => k33_spectrum hp) (by decide +kernel)

theorem tetra_head :
    (∑ C ∈ Mesh.cycles tetra.graph, tetra.law.map (lengthOn C)) (Set.Ioo (4/3) (4/3+1/100)) = 0 :=
  clear tetra tetraBands tetra_all_cycles (fun _ hp => tetra_spectrum hp) (by decide +kernel)

end DistinctCycleLengths.V2K14.Prescribed
