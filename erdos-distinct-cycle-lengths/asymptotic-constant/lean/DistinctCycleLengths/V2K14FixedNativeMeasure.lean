module
public import DistinctCycleLengths.V2K14FixedQuadraticCap
public import DistinctCycleLengths.V2K14FixedFineLocal

/-! One native measure controls both scales of the proof. Its density
uses the signed polynomial on the open interior of each native span.
All breakpoints are Lebesgue-null, so this convention loses no mass. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def Sweep.density (s : Sweep) (n : Nat) (t : ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin n, (rawSpan s i.val).indicator (fun z => ENNReal.ofReal ((s.knot i.val).value z)) t

def Sweep.envelope (s : Sweep) (n : Nat) : Measure ℝ := volume.withDensity (s.density n)

theorem ordered_times (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (checks : ∀j<n, rawOK s cap j) :
    StrictMono (fun j : Fin (n+1) => (s.knot j.val).time) :=
  Fin.strictMono_iff_lt_succ.mpr (fun i => (raw_geometry s cap i.val (checks i.val i.isLt)).2.2.1)

private theorem density_eq (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (checks : ∀j<n, rawOK s cap j) (j : Fin n) {t : ℝ} (hit : t∈rawSpan s j.val) :
    s.density n t = ENNReal.ofReal ((s.knot j.val).value t) := by
  have order := (ordered_times s n cap checks).monotone
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : t∈rawSpan s k.val
    · have same : k=j := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with h|h
        · have b := order (show k.succ ≤ j.castSucc from h)
          exact (not_lt_of_ge (b.trans hit.1.le)) hk.2
        · have b := order (show j.succ ≤ k.castSucc from h)
          exact (not_lt_of_ge (b.trans hk.1.le)) hit.2
      subst k
      exact (indicator_of_mem hit _).le
    · rw [indicator_of_notMem hk]; exact bot_le
  · calc
      _ = (rawSpan s j.val).indicator (fun z => ENNReal.ofReal ((s.knot j.val).value z)) t :=
        (indicator_of_mem hit _).symm
      _ ≤ _ := le_iSup (fun k : Fin n =>
        (rawSpan s k.val).indicator (fun z => ENNReal.ofReal ((s.knot k.val).value z)) t) j

private theorem raw_cell (s : Sweep) (cap : Nat → Nat) (j : Nat) (h : rawOK s cap j) {t : ℝ}
    (hit : t∈rawSpan s j) :
    t ∈ gridCell ⟨coarseCell (s.knot j),(raw_geometry s cap j h).2.2.2.1⟩ := by
  obtain ⟨_,_,_,_,lo,hi⟩ := raw_geometry s cap j h
  have edges := And.intro (lo.trans hit.1.le) (hit.2.trans_le hi)
  unfold gridCell
  split
  · exact ⟨edges.1,edges.2.le⟩
  · exact edges

theorem envelope_coarse (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (checks : ∀j<n, rawOK s cap j) (i : CellIndex) :
    (s.envelope n).restrict (gridCell i) ≤
      ENNReal.ofReal ((cap i.val : ℝ)/10^23) • volume.restrict (gridCell i) := by
  rw [Sweep.envelope,restrict_withDensity (grid_measurable i),← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ:=volume) (grid_measurable i)] with t ht
  apply iSup_le
  intro j
  by_cases hit : t∈rawSpan s j.val
  · have ok := checks j.val j.isLt
    let k : CellIndex := ⟨coarseCell (s.knot j.val),(raw_geometry s cap j.val ok).2.2.2.1⟩
    have hk : t ∈ gridCell k := raw_cell s cap j.val ok hit
    have eq : k = i := by
      by_contra ne
      exact Set.disjoint_left.mp (grid_disjoint ne) hk ht
    rw [indicator_of_mem hit,← eq]
    exact ENNReal.ofReal_le_ofReal (raw_value_le s cap j.val ok hit)
  · rw [indicator_of_notMem hit]; exact bot_le

theorem envelope_fine (s : Sweep) (n : Nat) (cap : Nat → Nat)
    (size : s.knots=n+1) (checks : ∀j<n, rawOK s cap j) (r : Row) (p : FineRow)
    (j : Nat) (ok : linked s r p j) :
    (s.envelope n).restrict (span r) = nativeMeasure r p := by
  simp only [linked,decide_eq_true_eq] at ok
  obtain ⟨index,coeff,lo,hi⟩ := ok
  rw [size] at index
  have bound : j<n := by omega
  obtain ⟨posL,posH,_,_,_,_⟩ := raw_geometry s cap j (checks j bound)
  let x := s.knot j
  let y := s.knot (j+1)
  have xd : (0:ℝ)<x.denominator := by exact_mod_cast posL
  have yd : (0:ℝ)<y.denominator := by exact_mod_cast posH
  have low : x.time ≤ (lower r:ℝ) := by
    have b : (x.numerator:ℝ)*33323*CurrentResidual.scale ≤ (r.lo:ℝ)*50000*x.denominator := by exact_mod_cast lo
    norm_num [Knot.time,Knot.coord,lower,CurrentResidual.scale] at b ⊢
    field_simp; linarith only [b]
  have high : (upper r:ℝ) ≤ y.time := by
    have b : (r.hi:ℝ)*50000*y.denominator ≤ (y.numerator:ℝ)*33323*CurrentResidual.scale := by exact_mod_cast hi
    norm_num [Knot.time,Knot.coord,upper,CurrentResidual.scale] at b ⊢
    field_simp; linarith only [b]
  rw [Sweep.envelope,restrict_withDensity (show MeasurableSet (span r) from measurableSet_Ioo),nativeMeasure]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (span r) from measurableSet_Ioo)] with t ht
  have hit : t ∈ rawSpan s j := ⟨low.trans_lt ht.1,ht.2.trans_le high⟩
  calc
    _ = ENNReal.ofReal ((s.knot j).value t) := density_eq s n cap checks ⟨j,bound⟩ hit
    _ = _ := by norm_num [Knot.value,coeff,FineRow.native,fixedScale]

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile
