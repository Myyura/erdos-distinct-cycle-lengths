module
public import DistinctCycleLengths.V2K14FixedRowSign

/-! The native upper density is the sum of 969 original source densities.
A coefficient can be negative. We first sum in the real vector space of
polynomials, then pass to the nonnegative measures using the verified
sign on every active interval. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open Finset MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

def Sweep.rowCoeff (s : Sweep) (r : Fin 969) (j : Nat) : Coeff :=
  ∑ i : Fin s.count, if (s.source i.val).row % 969 = r.val then s.activeCoeff i.val j else 0

def Sweep.rowDensity (s : Sweep) (r : Fin 969) (n : Nat) (t : ℝ) : ℝ≥0∞ :=
  ∑ j : Fin n, (rawSpan s j.val).indicator (fun z => ENNReal.ofReal (evaluation z (s.rowCoeff r j.val))) t

def Sweep.rowMeasure (s : Sweep) (r : Fin 969) (n : Nat) : Measure ℝ :=
  volume.withDensity (s.rowDensity r n)

theorem row_nonneg (s : Sweep) (n : Nat) (cap : Nat → Nat) (size : s.knots=n+1)
    (checks : ∀j<n, rawOK s cap j) (pieces : ∀i<s.count,pieceOK s i)
    (r : Fin 969) (j : Fin n) (t : ℝ) (hit : t∈rawSpan s j.val) :
    0≤ evaluation t (s.rowCoeff r j.val) := by
  rw [Sweep.rowCoeff,map_sum]
  apply sum_nonneg
  intro i _
  split
  · exact active_nonneg s n cap size checks i.val j.val (pieces i.val i.isLt) j.isLt t hit
  · rw [map_zero]

theorem piece_le_row (s : Sweep) (n : Nat) (cap : Nat → Nat) (size : s.knots=n+1)
    (checks : ∀j<n, rawOK s cap j) (pieces : ∀i<s.count,pieceOK s i)
    (r : Fin 969) (j : Fin n) (t : ℝ) (hit : t∈rawSpan s j.val)
    (i : Fin s.count) (same : (s.source i.val).row=r.val)
    (live : (s.source i.val).lo≤j.val ∧ j.val<(s.source i.val).hi) :
    evaluation t (s.source i.val).coeff ≤ evaluation t (s.rowCoeff r j.val) := by
  let f : Fin s.count → ℝ := fun k => evaluation t
    (if (s.source k.val).row%969=r.val then s.activeCoeff k.val j.val else 0)
  have nn (k : Fin s.count) : 0≤f k := by
    dsimp [f]
    split
    · exact active_nonneg s n cap size checks k.val j.val (pieces k.val k.isLt) j.isLt t hit
    · rw [map_zero]
  have sel : f i = evaluation t (s.source i.val).coeff := by
    dsimp [f]
    rw [same,Nat.mod_eq_of_lt r.isLt,ite_eq_left (Eq.refl _)]
    exact congrArg (evaluation t) (ite_eq_left live)
  rw [← sel,Sweep.rowCoeff,map_sum]
  exact single_le_sum (fun k _ => nn k) (mem_univ i)

theorem coeff_by_source (s : Sweep) (j : Nat) :
    ∑ r : Fin 969, s.rowCoeff r j = ∑ i : Fin s.count, s.activeCoeff i.val j := by
  simp only [Sweep.rowCoeff]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  let k : Fin 969 := ⟨(s.source i.val).row%969,Nat.mod_lt _ (by decide)⟩
  have eq (r : Fin 969) : ((s.source i.val).row%969=r.val) ↔ k=r := by change (k.val=r.val) ↔ k=r; exact Fin.ext_iff.symm
  simp_rw [eq]
  simp

private theorem distinct_spans (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (checks : ∀j<n,rawOK s cap j) {j k : Fin n} (ne : j ≠ k) {t : ℝ}
    (hj : t∈rawSpan s j.val) : t∉rawSpan s k.val := by
  have mono := (ordered_times s n cap checks).monotone
  intro hk
  rcases lt_or_gt_of_ne ne with h|h
  · have b := mono (show j.succ≤k.castSucc from h)
    exact (not_lt_of_ge (b.trans hk.1.le)) hj.2
  · have b := mono (show k.succ≤j.castSucc from h)
    exact (not_lt_of_ge (b.trans hj.1.le)) hk.2

private theorem sum_single_span (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (checks : ∀j<n,rawOK s cap j) (t : ℝ) :
    (∑ j : Fin n, (rawSpan s j.val).indicator (fun z => ENNReal.ofReal ((s.knot j.val).value z)) t)
      = s.density n t := by
  by_cases any : ∃ j : Fin n,t∈rawSpan s j.val
  · obtain ⟨j,mem⟩ := any
    rw [sum_eq_single j,indicator_of_mem mem]
    · apply le_antisymm
      · calc
          _ = (rawSpan s j.val).indicator (fun z => ENNReal.ofReal ((s.knot j.val).value z)) t :=
            (indicator_of_mem mem _).symm
          _ ≤ _ := le_iSup (fun k : Fin n => (rawSpan s k.val).indicator (fun z => ENNReal.ofReal ((s.knot k.val).value z)) t) j
      · apply iSup_le; intro k
        by_cases eq : j=k
        · subst k; rw [indicator_of_mem mem]
        · rw [indicator_of_notMem (distinct_spans s n cap checks eq mem)]
          exact bot_le
    · intro k _ ne; rw [indicator_of_notMem (distinct_spans s n cap checks ne.symm mem)]
    · simp
  · have none (j : Fin n) : t∉rawSpan s j.val := fun h => any ⟨j,h⟩
    simp [Sweep.density,indicator_of_notMem (none _)]

theorem row_densities (s : Sweep) (n : Nat) (cap : Nat → Nat) (size : s.knots=n+1)
    (valid : s.Valid) (checks : ∀j<n,rawOK s cap j) (pieces : ∀i<s.count,pieceOK s i) (t : ℝ) :
    ∑ r : Fin 969, s.rowDensity r n t = s.density n t := by
  simp only [Sweep.rowDensity]
  rw [sum_comm,← sum_single_span s n cap checks t]
  refine sum_congr rfl fun j _ => ?_
  by_cases hit : t∈rawSpan s j.val
  · simp only [indicator_of_mem hit]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => row_nonneg s n cap size checks pieces r j t hit),
      ← map_sum,coeff_by_source,s.native_total valid j.val (by rw [size]; omega)]
    rfl
  · simp [indicator_of_notMem hit]

private theorem measurable_row (s : Sweep) (r : Fin 969) (n : Nat) : Measurable (s.rowDensity r n) := by
  unfold Sweep.rowDensity
  apply Finset.measurable_fun_sum
  intro j _
  apply Measurable.indicator _ measurableSet_Ioo
  change Measurable (fun z : ℝ => ENNReal.ofReal
    (((_ : ℝ)+_*(50000*z/33323)+_*(50000*z/33323)^2)/(10^22:ℝ)))
  fun_prop

theorem sum_density {ι : Type} (is : Finset ι) (f : ι → ℝ → ℝ≥0∞)
    (all : ∀ i, Measurable (f i)) :
    (∑ i∈is, volume.withDensity (f i)) = volume.withDensity (fun t : ℝ => ∑ i∈is,f i t) := by
  induction is using Finset.induction_on with
  | empty => simp
  | insert i is hi ih =>
    rw [sum_insert hi,ih]
    simp only [sum_insert hi]
    exact (withDensity_add_left (all i) (fun t => ∑ k∈is,f k t)).symm

theorem row_measures (s : Sweep) (n : Nat) (cap : Nat → Nat) (size : s.knots=n+1)
    (valid : s.Valid) (checks : ∀j<n,rawOK s cap j) (pieces : ∀i<s.count,pieceOK s i) :
    ∑ r : Fin 969, s.rowMeasure r n = s.envelope n := by
  rw [Sweep.envelope]
  simp only [Sweep.rowMeasure]
  rw [sum_density _ _ (fun i => measurable_row s i n)]
  exact congrArg (fun f : ℝ→ℝ≥0∞ => volume.withDensity f)
    (funext (row_densities s n cap size valid checks pieces))

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile
