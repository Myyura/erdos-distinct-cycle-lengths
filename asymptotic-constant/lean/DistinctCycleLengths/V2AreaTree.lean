module
public import DistinctCycleLengths.V2AreaEndpoints

/-! A dyadic integral certificate. The leaves use either the endpoint
chord of the convex hull or the exact exponential integral. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Real Set MeasureTheory
noncomputable section

def qAt (p : QPoint) (t : ℚ) := p.2-p.1*t

def upperAt (ps : List QPoint) (t v : ℚ) : ℚ :=
  ps.foldr (fun p r => max (qAt p t) r) v

theorem qAt_cast (p : QPoint) (t : ℚ) : (qAt p t : ℝ) = atLength p t := by
  push_cast [qAt,atLength]; rfl

theorem upperAt_sound (ps : List QPoint) {t v : ℚ} (h : exponential t ≤ v) :
    hullPrice ps t ≤ (upperAt ps t v : ℝ) := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    change max _ _ ≤ (↑(max (qAt p t) (upperAt ps t v)):ℝ)
    rw [Rat.cast_max,qAt_cast]; exact max_le_max le_rfl ih

def tangentTest (ps : List QPoint) (a b : ℚ) (L : Interval) : Bool :=
  ps.all (fun p => decide (qAt p a ≤ L.lo ∧ qAt p b ≤ L.lo-(L.hi/aLow)*(b-a)))

theorem tangent_sound (ps : List QPoint) {a b : ℚ} {L : Interval}
    (hl : Encloses L (exponential a)) (test : tangentTest ps a b L = true)
    {t : ℝ} (ht : t ∈ Icc (a:ℝ) b) : hullPrice ps t = exponential t := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (_ && tangentTest ps a b L) = true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨left,right⟩,rest⟩ := test
    have H₁ := (Rat.cast_le (K := ℝ)).mpr left
    have H₂ := (Rat.cast_le (K := ℝ)).mpr right
    simp only [qAt_cast,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,atLength] at H₁ H₂
    let slope := (L.hi:ℝ)/aLow
    have lp : (0:ℝ)<aLow := by norm_num [aLow]
    have slopeBound : exponential a/temperature ≤ slope :=
      div_le_div₀ ((exp_pos' _).le.trans hl.2) hl.2 lp a_enclosure.1
    have mid : atLength p t ≤ L.lo-slope*(t-a) := by
      unfold atLength
      by_cases H : (p.1:ℝ) ≤ slope
      · nlinarith only [H₂,mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr ht.2),show slope=(L.hi:ℝ)/aLow from rfl]
      · have H' : slope ≤ (p.1:ℝ) := (le_of_not_ge H)
        nlinarith only [H₁,mul_nonneg (sub_nonneg.mpr H') (sub_nonneg.mpr ht.1)]
    have e := mul_le_mul_of_nonneg_right slopeBound (sub_nonneg.mpr ht.1)
    exact (show max (atLength p t) (hullPrice ps t) = exponential t by
      rw [ih rest,max_eq_right (mid.trans ((sub_le_sub hl.1 e).trans (exponential_tangent t a)))])

inductive AreaTree where
  | chord
  | exponentialPiece
  | split (mid : Interval) (left right : AreaTree)

def AreaTree.valid (ps : List QPoint) (a b : ℚ) (L R : Interval) : AreaTree → Bool
  | .chord => true
  | .exponentialPiece => tangentTest ps a b L
  | .split M l r =>
    decide (0 ≤ L.lo ∧ 0 ≤ R.lo ∧ 0 ≤ M.hi ∧ M.lo^2 ≤ L.lo*R.lo ∧ L.hi*R.hi ≤ M.hi^2) &&
      l.valid ps a ((a+b)/2) L M && r.valid ps ((a+b)/2) b M R

def AreaTree.bill (ps : List QPoint) (a b : ℚ) (L R : Interval) : AreaTree → ℚ
  | .chord => (b-a)*(upperAt ps a L.hi+upperAt ps b R.hi)/2
  | .exponentialPiece => aHigh*(L.hi-R.lo)
  | .split M l r => l.bill ps a ((a+b)/2) L M + r.bill ps ((a+b)/2) b M R

theorem AreaTree.sound (tree : AreaTree) (ps : List QPoint) {a b : ℚ} {L R : Interval}
    (ab : a<b) (hl : Encloses L (exponential a)) (hr : Encloses R (exponential b))
    (ok : tree.valid ps a b L R = true) :
    (∫ t in (a:ℝ)..b, hullPrice ps t) ≤ (tree.bill ps a b L R:ℝ) := by
  have lt : (a:ℝ)<b := by exact_mod_cast ab
  induction tree generalizing a b L R with
  | chord =>
    simp only [AreaTree.bill,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
    exact chord_integral ps lt (upperAt_sound ps hl.2) (upperAt_sound ps hr.2)
  | exponentialPiece =>
    have same : (∫ t in (a:ℝ)..b, hullPrice ps t) = ∫ t in (a:ℝ)..b, exponential t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le lt.le]; exact fun t ht => tangent_sound ps hl ok ht
    rw [same,exponential_integral]
    simp only [AreaTree.bill,Rat.cast_mul,Rat.cast_sub]
    have diff : exponential b ≤ exponential a := by
      unfold exponential
      apply mul_le_mul_of_nonneg_left _ temperature_pos.le
      apply exp_le_exp.mpr
      exact sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_left lt.le _) temperature_pos.le) _
    exact mul_le_mul a_enclosure.2 (sub_le_sub hl.2 hr.1) (sub_nonneg.mpr diff)
      (temperature_pos.le.trans a_enclosure.2)
  | split M l r ih₁ ih₂ =>
    simp only [AreaTree.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨a₁,a₂,a₃,a₄,a₅⟩,lc⟩,rc⟩ := ok
    have mid := midpoint_enclosed hl hr ⟨a₁,a₂,a₃⟩ ⟨a₄,a₅⟩
    have left := ih₁ (by linarith : a<(a+b)/2) hl mid lc (by exact_mod_cast (show a<(a+b)/2 by linarith))
    have right := ih₂ (by linarith : (a+b)/2<b) mid hr rc (by exact_mod_cast (show (a+b)/2<b by linarith))
    have c := hull_continuous ps
    rw [←intervalIntegral.integral_add_adjacent_intervals (b := (↑((a+b)/2):ℝ))
      (c.intervalIntegrable ..) (c.intervalIntegrable ..)]
    simpa only [AreaTree.bill,Rat.cast_add] using add_le_add left right

end
end DistinctCycleLengths.V2.TwoState
