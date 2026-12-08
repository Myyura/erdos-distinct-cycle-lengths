module
public import DistinctCycleLengths.V2K14RoleLookup

/-! Testing the actual endpoints of labelled cycles against the short
reservoir. The two comparisons are on integers, including for a
descending affine interval. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open V2MaskGraph V2K14Fixed MetricFamily MeasureTheory Finset Set
open scoped ENNReal Classical

def clearPair (r : AffineRow) (ab : ℕ × ℕ) : Bool :=
  decide (ab.1 ≠ ab.2 ∧
     (3*33323*max ab.1 ab.2 ≤ 4*50000*r.edgeDen ∨
      403*50000*r.edgeDen ≤ 300*33323*min ab.1 ab.2))

def clearsReservoir (p : AffineRow × Spectrum.Verified) : Bool :=
  p.2.data.masks.all fun w => clearPair p.1 (endpointPair p.1 w)

private theorem clearPair_zero (r : AffineRow) (ab : ℕ × ℕ) (valid : r.valid)
    (clear : clearPair r ab) : integerBand r ab (Ioo (4/3) (4/3+1/100)) = 0 := by
  obtain ⟨ne,side⟩ := of_decide_eq_true clear
  have den : 0 < (r.edgeDen:ℝ) := by
    simp only [AffineRow.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact_mod_cast valid.1.2.1
  let e (n : ℕ) : ℝ := AffineRow.scale*n/r.edgeDen
  have monotone : Monotone e := fun a b h => by
    dsimp [e]
    gcongr
    · norm_num [AffineRow.scale]
  have empty : Ioo (4/3:ℝ) (4/3+1/100) ∩ Ioo (min (e ab.1) (e ab.2)) (max (e ab.1) (e ab.2)) = ∅ := by
    rw [← monotone.map_min,← monotone.map_max]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases side with lo|hi
    · have bound : e (max ab.1 ab.2) ≤ 4/3 := by
        apply (div_le_iff₀ den).mpr
        have h : 3*33323*(max ab.1 ab.2:ℕ) ≤ 4*50000*r.edgeDen := lo
        have hh : (3:ℝ)*33323*(max ab.1 ab.2:ℕ) ≤ 4*50000*(r.edgeDen:ℝ) := by exact_mod_cast h
        unfold AffineRow.scale
        linarith
      exact (not_lt_of_ge bound) (ht.1.1.trans ht.2.2)
    · have bound : 4/3+1/100 ≤ e (min ab.1 ab.2) := by
        apply (le_div_iff₀ den).mpr
        have hh : (403:ℝ)*50000*(r.edgeDen:ℝ) ≤ 300*33323*(min ab.1 ab.2:ℕ) := by exact_mod_cast hi
        unfold AffineRow.scale
        linarith
      exact (not_lt_of_ge bound) (ht.2.1.trans ht.1.2)
  rw [integerBand,ite_eq_right ne]
  simp only [V2Affine.intervalLaw,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioo]
  rw [empty]
  simp

/-- Actual absence of all cycle mass on the reservoir for a checked graph row. -/
theorem no_reservoir_mass {p : AffineRow × Spectrum.Verified}
    (valid : p.1.valid) (aligned : Spectrum.aligned p.1 p.2) (clear : clearsReservoir p) :
    (∑ C ∈ Mesh.cycles p.1.graph, p.1.law.map (lengthOn C)) (Ioo (4/3) (4/3+1/100)) = 0 := by
  rw [integer_marginals valid aligned,List.map_map]
  have lift (ms : List ℕ) (h : ∀ w ∈ ms, clearPair p.1 (endpointPair p.1 w)) :
      ((ms.map (integerBand p.1 ∘ endpoints p.1)).sum) (Ioo (4/3) (4/3+1/100)) = 0 := by
    induction ms with
    | nil => simp
    | cons w ws ih =>
      have hw := clearPair_zero p.1 _ valid (h w (by simp))
      rw [endpointPair_eq] at hw
      simp only [List.map_cons,List.sum_cons,Measure.add_apply,Function.comp_apply,hw,
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu)),add_zero]
  exact lift _ (List.all_eq_true.mp clear)

end DistinctCycleLengths.V2K14.Ledger
