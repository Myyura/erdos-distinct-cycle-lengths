module
public import DistinctCycleLengths.V2PriceArea

/-! Outward rational enclosures for the two endpoints of the integration
interval. Every dyadic midpoint can subsequently be checked by squaring. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Real
open scoped Classical
noncomputable section

def aLow : ℚ := 112313808933205801262/10^20
def aHigh : ℚ := 112313808933205801263/10^20
def cRat : ℚ := (1557/1699)*(8/3-1699/2000)
theorem centre_rat : (cRat : ℝ) = centre := by norm_num [cRat,centre,alpha,beta,kappa]

theorem a_enclosure : (aLow:ℝ) ≤ temperature ∧ temperature ≤ (aHigh:ℝ) := by
  have L := (unitLog_bounds 2 (by norm_num) 26).1
  have H := (unitLog_bounds 2 (by norm_num) 26).2
  norm_num only [Rat.cast_ofNat] at L H
  have eq₁ : aLow*unitLogUpper 2 26 ≤ 1557/2000 := by decide +kernel
  have eq₂ : (1557:ℚ)/2000 ≤ aHigh*unitLogLower 2 26 := by decide +kernel
  have r₁ := (Rat.cast_le (K := ℝ)).mpr eq₁
  have r₂ := (Rat.cast_le (K := ℝ)).mpr eq₂
  push_cast at r₁ r₂
  have pl : 0 ≤ (aLow : ℝ) := by norm_num [aLow]
  have ph : 0 ≤ (aHigh : ℝ) := by norm_num [aHigh]
  exact ⟨(le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
      ((mul_le_mul_of_nonneg_left H pl).trans r₁),
    (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr (r₂.trans (mul_le_mul_of_nonneg_left L ph))⟩

def spanLo (t : ℚ) := min ((cRat-t)/aLow) ((cRat-t)/aHigh)-1
def spanHi (t : ℚ) := max ((cRat-t)/aLow) ((cRat-t)/aHigh)-1

private theorem span_bounds (t : ℚ) : (spanLo t:ℝ) ≤ (centre-t)/temperature-1 ∧
    (centre-t)/temperature-1 ≤ (spanHi t:ℝ) := by
  have pl : 0 < (aLow:ℝ) := by norm_num [aLow]
  have ph : 0 < (aHigh:ℝ) := by norm_num [aHigh]
  simp only [spanLo,spanHi,Rat.cast_sub,Rat.cast_div,Rat.cast_min,Rat.cast_max,Rat.cast_one,centre_rat,
    sub_le_sub_iff_right]
  rcases le_total (0:ℝ) (centre-t) with hs|hs
  · exact ⟨(min_le_right ..).trans (div_le_div_of_nonneg_left hs temperature_pos a_enclosure.2),
      (div_le_div_of_nonneg_left hs pl a_enclosure.1).trans (le_max_left ..)⟩
  · exact ⟨(min_le_left ..).trans (by simpa only [neg_div,neg_le_neg_iff] using div_le_div_of_nonneg_left (neg_nonneg.mpr hs) pl a_enclosure.1),
      (le_max_right ..) |> le_trans (by simpa only [neg_div,neg_le_neg_iff] using div_le_div_of_nonneg_left (neg_nonneg.mpr hs) temperature_pos a_enclosure.2)⟩

structure Interval where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

def Encloses (q : Interval) (x : ℝ) : Prop := (q.lo:ℝ) ≤ x ∧ x ≤ (q.hi:ℝ)

def endpointCheck (t : ℚ) (q : Interval) (s : ℕ) : Bool :=
  decide (0 < q.lo ∧ 0 < q.hi ∧ 1 ≤ 2^s*(q.lo/aLow) ∧ 1 ≤ 2^s*(q.hi/aHigh) ∧
    logUpper (q.lo/aLow) s 26 ≤ spanLo t ∧ spanHi t ≤ logLower (q.hi/aHigh) s 26)

theorem endpoint_sound {t : ℚ} {q : Interval} {s : ℕ} (ok : endpointCheck t q s = true) :
    Encloses q (exponential t) := by
  obtain ⟨lp,hp,sl,sh,lower,upper⟩ := of_decide_eq_true ok
  have pl : 0 < aLow := by decide +kernel
  have ph : 0 < aHigh := by decide +kernel
  have left := ((log_bounds (div_pos lp pl) sl 26).2.trans ((Rat.cast_le (K := ℝ)).mpr lower)).trans
    (span_bounds t).1
  have right := (span_bounds t).2.trans (((Rat.cast_le (K := ℝ)).mpr upper).trans
    (log_bounds (div_pos hp ph) sh 26).1)
  have rl : (0:ℝ) < ↑(q.lo/aLow) := by exact_mod_cast div_pos lp pl
  have rh : (0:ℝ) < ↑(q.hi/aHigh) := by exact_mod_cast div_pos hp ph
  have lo := (Real.log_le_iff_le_exp rl).mp left
  have hi := (Real.le_log_iff_exp_le rh).mp right
  rw [Rat.cast_div] at lo hi
  have apl : 0 < (aLow:ℝ) := by exact_mod_cast pl
  have aph : 0 < (aHigh:ℝ) := by exact_mod_cast ph
  have elo := (div_le_iff₀ apl).mp lo
  have ehi := (le_div_iff₀ aph).mp hi
  unfold Encloses exponential
  constructor
  · calc
      _ ≤ _ := elo
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right a_enclosure.1 (exp_pos _).le
  · calc
      _ ≤ (aHigh:ℝ)*exp ((centre-↑t)/temperature-1) :=
        mul_le_mul_of_nonneg_right a_enclosure.2 (exp_pos _).le
      _ ≤ _ := by rwa [mul_comm]

def startBound : Interval :=
  ⟨1820004110395406504/10^18,1820004110395406506/10^18⟩
def endBound : Interval :=
  ⟨620714822490188583/10^33,620714822490188586/10^33⟩

theorem start_enclosed : Encloses startBound (exponential 0) := by
  simpa using endpoint_sound (t := 0) (q := startBound) (s := 0) (by decide +kernel)

theorem end_enclosed : Encloses endBound (exponential 40) := by
  simpa using endpoint_sound (t := 40) (q := endBound) (s := 51) (by decide +kernel)

theorem midpoint_enclosed {a b : ℚ} {L M R : Interval}
    (l : Encloses L (exponential a)) (r : Encloses R (exponential b))
    (pos : 0 ≤ L.lo ∧ 0 ≤ R.lo ∧ 0 ≤ M.hi)
    (test : M.lo^2 ≤ L.lo*R.lo ∧ L.hi*R.hi ≤ M.hi^2) :
    Encloses M (exponential (↑((a+b)/2):ℝ)) := by
  have eq : exponential (↑((a+b)/2):ℝ)^2 = exponential a*exponential b := by
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,exponential,mul_pow]
    rw [← Real.exp_nat_mul]
    calc
      _ = temperature^2*exp (((centre-(a:ℝ))/temperature-1)+((centre-b)/temperature-1)) := by
        congr 2; push_cast; ring
      _ = _ := by rw [exp_add]; ring
  have ll : (0:ℝ) ≤ L.lo := by exact_mod_cast pos.1
  have rr : (0:ℝ) ≤ R.lo := by exact_mod_cast pos.2.1
  have mm : (0:ℝ) ≤ M.hi := by exact_mod_cast pos.2.2
  have left := (Rat.cast_le (K := ℝ)).mpr test.1
  have right := (Rat.cast_le (K := ℝ)).mpr test.2
  push_cast at left right
  have lbound := left.trans (mul_le_mul l.1 r.1 rr (exp_pos' _).le)
  have rbound := (mul_le_mul l.2 r.2 (exp_pos' _).le ((exp_pos' _).le.trans l.2)).trans right
  rw [←eq] at lbound rbound
  constructor
  · exact le_of_sq_le_sq lbound (exp_pos' _).le
  · exact le_of_sq_le_sq rbound mm

end
end DistinctCycleLengths.V2.TwoState
