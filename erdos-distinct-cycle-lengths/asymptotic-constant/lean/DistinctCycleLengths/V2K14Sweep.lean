module
public import DistinctCycleLengths.V2K14Row
public import DistinctCycleLengths.CertificateDensity

/-! An integer upper density for each affine cycle and a verified
dyadic interval check. Each interval is discarded once its total
overlapping band weight is within budget. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate Finset Set MeasureTheory MetricFamily
open scoped ENNReal

def budget : ℕ := 100000

def SixRow.upper (r : SixRow) (s : Finset (Fin 6)) : Band :=
  let a := endpoint r.start s
  let b := endpoint r.finish s
  let l := min a b
  let h := max a b
  let den := Q*33323*(h-l)
  ⟨l, h, (r.mass*16000000*budget + den)/den⟩

def upperBands (rs : List SixRow) : List Band := rs.flatMap (fun r => cycles.map r.upper)

def weight (bs : List Band) : ℕ := (bs.map Band.mass).sum

def overlaps (a b : ℕ) (u : Band) : Bool := decide (u.lo < b ∧ a < u.hi)

def check : ℕ → ℕ → List Band → Bool
  | 0, a, bs => decide (weight (bs.filter (overlaps a (a+1))) ≤ budget)
  | d+1, a, bs =>
    let active := bs.filter (overlaps a (a+2^(d+1)))
    decide (weight active ≤ budget) ||
      (check d a active && check d (a+2^d) active)

private theorem height_le_weight (bs : List Band) (x : ℕ) : height x bs ≤ weight bs := by
  induction bs with
  | nil => simp [height, weight]
  | cons b bs ih =>
    simp only [height, weight, List.map_cons, List.sum_cons] at *
    split <;> omega

private theorem local_height (bs : List Band) {a b x : ℕ} (ha : a ≤ x) (hb : x < b) :
    height x (bs.filter (overlaps a b)) = height x bs := by
  induction bs with
  | nil => rfl
  | cons u us ih =>
    by_cases h : u.lo < b ∧ a < u.hi
    · simp [overlaps, h, height] at *
      exact ih
    · have off : ¬u.active x := by unfold Band.active; omega
      simp [overlaps, h, height, off] at *
      exact ih

theorem checked_height (d a : ℕ) (bs : List Band) (ok : check d a bs = true)
    (x : ℕ) (ha : a ≤ x) (hb : x < a+2^d) : height x bs ≤ budget := by
  rw [← local_height bs ha hb]
  induction d generalizing a bs with
  | zero =>
    have bound : weight (bs.filter (overlaps a (a+1))) ≤ budget := of_decide_eq_true ok
    simpa using (height_le_weight _ x).trans bound
  | succ d ih =>
    change (decide (_ ≤ _) || (_ && _)) = true at ok
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with easy | ⟨left,right⟩
    · exact (height_le_weight _ _).trans easy
    · let active := bs.filter (overlaps a (a+2^(d+1)))
      by_cases cut : x < a+2^d
      · have h := ih a active left ha cut
        simpa only [local_height active ha cut] using h
      · have low : a+2^d ≤ x := by omega
        have high : x < a+2^d+2^d := by rw [pow_succ] at hb; omega
        have h := ih (a+2^d) active right low high
        simpa only [local_height active low high] using h

theorem checked_filtered_height (d a : ℕ) (bs : List Band)
    (ok : check d a (bs.filter (overlaps a (a+2^d))) = true)
    (x : ℕ) (ha : a ≤ x) (hb : x < a+2^d) : height x bs ≤ budget := by
  rw [← local_height bs ha hb]
  exact checked_height d a _ ok x ha hb

end DistinctCycleLengths.V2K14
