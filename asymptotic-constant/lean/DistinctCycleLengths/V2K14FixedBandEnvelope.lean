module
public import DistinctCycleLengths.V2K14FixedBandUnits
public import DistinctCycleLengths.V2K14FixedRowSum

/-! The 81,502 grouped affine endpoint pairs carry exact uniform
densities in their native coordinate. The local integer sweeps dominate
these densities by the original, once-rounded fixed-row polynomials. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
open Finset MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

def Trace.rate (a : Trace) : ℝ := ((a.massNum:ℝ)*a.edgeDen)/((a.massDen:ℝ)*a.multiple)

def Trace.interval (a : Trace) (s : Sweep) (i : Nat) : Set ℝ :=
  let p := a.band i
  Ioo (s.knot (a.cut p.lo).location).time (s.knot (a.cut p.hi).location).time

def Trace.bandDensity (a : Trace) (s : Sweep) (t : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin a.bands, (a.interval s i.val).indicator (fun _ => ENNReal.ofReal (a.rate*(a.band i.val).units)) t

def Trace.bandMeasure (a : Trace) (s : Sweep) : Measure ℝ := volume.withDensity (a.bandDensity s)

theorem Trace.rate_nonneg (a : Trace) : 0≤a.rate := by unfold Trace.rate; positivity

private theorem local_pay (a : Trace) (s : Sweep) (v : a.Valid s) (n : Nat) (cap : Nat → Nat)
    (size : s.knots=n+1) (checks : ∀j<n,rawOK s cap j) (signs : ∀i<s.count,pieceOK s i)
    (j : Fin n) (t : ℝ) (hit : t∈rawSpan s j.val) :
    a.rate*a.globalUnits j.val ≤ evaluation t (s.rowCoeff ⟨a.id,v.id_lt⟩ j.val) := by
  obtain z|⟨i,id,l,h,c,pay⟩ := profile_slot a s v j.val
  · rw [z,Nat.cast_zero,mul_zero]
    exact row_nonneg s n cap size checks signs _ j t hit
  · have source := piece_le_row s n cap size checks signs ⟨a.id,v.id_lt⟩ j t hit i id ⟨l,h⟩
    apply le_trans _ source
    have amount : (a.massNum:ℝ)*a.edgeDen*a.globalUnits j.val*10^22 ≤
        ((s.source i.val).coeff.1:ℝ)*((a.massDen:ℝ)*a.multiple) := by exact_mod_cast pay
    have mass : 0<(a.massDen:ℝ) := by exact_mod_cast v.mass_pos
    have mult : 0<(a.multiple:ℝ) := by exact_mod_cast v.multiple_pos
    change a.rate*a.globalUnits j.val ≤
      (((s.source i.val).coeff.1:ℝ)+(s.source i.val).coeff.2.1*(50000*t/33323)+
      (s.source i.val).coeff.2.2*(50000*t/33323)^2)/(10^22:ℝ)
    rw [c]
    simp only [Int.cast_zero,zero_mul,add_zero]
    unfold Trace.rate
    field_simp
    linarith only [amount]

private theorem endpoint_bounds (a : Trace) (s : Sweep) (v : a.Valid s) (i : Fin a.bands) :
    (a.cut (a.band i.val).lo).location<s.knots ∧ (a.cut (a.band i.val).hi).location<s.knots := by
  have info := v.bands i.val i.isLt
  simp only [Trace.bandOK,decide_eq_true_eq] at info
  have lower := v.cuts (a.band i.val).lo (info.2.1.trans info.2.2.1)
  have upper := v.cuts (a.band i.val).hi info.2.2.1
  simp only [Trace.cutOK,decide_eq_true_eq] at lower upper
  exact ⟨lower.1,upper.1⟩

private theorem interval_hit (a : Trace) (s : Sweep) (v : a.Valid s) (n : Nat)
    (cap : Nat→Nat) (size : s.knots=n+1) (checks : ∀j<n,rawOK s cap j)
    (j : Fin n) (i : Fin a.bands) (t : ℝ) (ht : t∈rawSpan s j.val) :
    (t∈a.interval s i.val) ↔ a.localActive i.val j.val := by
  let l := (a.cut (a.band i.val).lo).location
  let h := (a.cut (a.band i.val).hi).location
  obtain ⟨bl,bh⟩ := endpoint_bounds a s v i
  rw [size] at bl bh
  let L : Fin (n+1) := ⟨l,bl⟩
  let H : Fin (n+1) := ⟨h,bh⟩
  have mono := (ordered_times s n cap checks).monotone
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · by_contra! ne
      have o := mono (show j.succ ≤ L from ne)
      exact (not_lt_of_ge (o.trans lo.le)) ht.2
    · by_contra! ne
      have o := mono (show H ≤ j.castSucc from ne)
      exact (not_lt_of_ge (o.trans ht.1.le)) hi
  · rintro ⟨lo,hi⟩
    exact ⟨(mono (show L ≤ j.castSucc from lo)).trans_lt ht.1,ht.2.trans_le (mono (show j.succ≤H from hi))⟩

private theorem band_density_on (a : Trace) (s : Sweep) (v : a.Valid s) (n : Nat)
    (cap : Nat→Nat) (size : s.knots=n+1) (checks : ∀j<n,rawOK s cap j)
    (j : Fin n) (t : ℝ) (ht : t∈rawSpan s j.val) :
    a.bandDensity s t = ENNReal.ofReal (a.rate*a.globalUnits j.val) := by
  have term (i : Fin a.bands) :
      (a.interval s i.val).indicator (fun _ => ENNReal.ofReal (a.rate*(a.band i.val).units)) t =
        ENNReal.ofReal (a.rate*((if a.localActive i.val j.val then (a.band i.val).units else 0 : Nat):ℝ)) := by
    by_cases z : a.localActive i.val j.val
    · rw [indicator_of_mem ((interval_hit a s v n cap size checks j i t ht).mpr z),ite_eq_left z]
    · rw [indicator_of_notMem (fun h => z ((interval_hit a s v n cap size checks j i t ht).mp h)),ite_eq_right z]
      simp
  simp only [Trace.bandDensity,term]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg a.rate_nonneg (Nat.cast_nonneg _)),
    ← mul_sum,Trace.globalUnits,Nat.cast_sum]

private theorem band_has_cell (a : Trace) (s : Sweep) (v : a.Valid s) (n : Nat)
    (cap : Nat→Nat) (size : s.knots=n+1) (checks : ∀j<n,rawOK s cap j)
    (i : Fin a.bands) (t : ℝ) (ht : t∈a.interval s i.val)
    (away : ∀ k : Fin (n+1),t ≠ (s.knot k.val).time) : ∃ j : Fin n,t∈rawSpan s j.val := by
  obtain ⟨lo,hi⟩ := ht
  obtain ⟨bl,bh⟩ := endpoint_bounds a s v i
  rw [size] at bl bh
  have above : ∃ k, k<n+1 ∧ t<(s.knot k).time := ⟨_,bh,hi⟩
  let k := Nat.find above
  have hk : k<n+1 ∧ t<(s.knot k).time := Nat.find_spec above
  have kn : k≠0 := by
    intro eq; rw [eq] at hk
    have lowest := (ordered_times s n cap checks).monotone
      (show (0:Fin (n+1))≤ ⟨(a.cut (a.band i.val).lo).location,bl⟩ from Fin.zero_le _)
    exact (not_lt_of_ge (lowest.trans lo.le)) hk.2
  have step : k-1+1=k := by omega
  have last : ¬t<(s.knot (k-1)).time := fun h =>
    Nat.find_min above (show k-1<k by omega) ⟨by omega,h⟩
  have ne := away ⟨k-1,by omega⟩
  exact ⟨⟨k-1,by omega⟩,lt_of_le_of_ne (le_of_not_gt last) (Ne.symm ne),step ▸ hk.2⟩

theorem band_measure_le_row (a : Trace) (s : Sweep) (v : a.Valid s) (n : Nat) (cap : Nat→Nat)
    (size : s.knots=n+1) (checks : ∀j<n,rawOK s cap j) (signs : ∀i<s.count,pieceOK s i) :
    a.bandMeasure s ≤ s.rowMeasure ⟨a.id,v.id_lt⟩ n := by
  apply withDensity_mono
  have excluded : ∀ᵐ t : ℝ ∂volume, ∀ k : Fin (n+1), t ≠ (s.knot k.val).time :=
    (ae_all_iff.mpr (fun k => Measure.ae_ne volume _))
  filter_upwards [excluded] with t away
  by_cases any : ∃ i : Fin a.bands,t∈a.interval s i.val
  · obtain ⟨i,hi⟩ := any
    obtain ⟨j,hj⟩ := band_has_cell a s v n cap size checks i t hi away
    rw [band_density_on a s v n cap size checks j t hj]
    calc
      _ ≤ ENNReal.ofReal (evaluation t (s.rowCoeff ⟨a.id,v.id_lt⟩ j.val)) :=
        ENNReal.ofReal_le_ofReal (local_pay a s v n cap size checks signs j t hj)
      _ = (rawSpan s j.val).indicator (fun z => ENNReal.ofReal (evaluation z (s.rowCoeff ⟨a.id,v.id_lt⟩ j.val))) t :=
        (indicator_of_mem hj (fun z => ENNReal.ofReal (evaluation z (s.rowCoeff ⟨a.id,v.id_lt⟩ j.val)))).symm
      _ ≤ _ := by
        unfold Sweep.rowDensity
        apply Finset.single_le_sum (f := fun k : Fin n => (rawSpan s k.val).indicator
          (fun z => ENNReal.ofReal (evaluation z (s.rowCoeff ⟨a.id,v.id_lt⟩ k.val))) t) _ (Finset.mem_univ j)
        exact fun _ _ => bot_le
  · have none (i : Fin a.bands) : t∉a.interval s i.val := fun h => any ⟨i,h⟩
    simp only [Trace.bandDensity,indicator_of_notMem (none _),sum_const_zero]
    exact bot_le

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile.Affine
