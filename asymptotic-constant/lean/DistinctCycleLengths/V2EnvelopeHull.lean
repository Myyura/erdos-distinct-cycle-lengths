module
public import DistinctCycleLengths.V2WordCatalogue

/-! A rational certificate for replacing a list of price lines by a smaller
polygon. Convex combinations preserve domination at every real length. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Finset Real
open scoped Classical

abbrev QPoint := ℚ × ℚ

def qStar (x y : QPoint) : QPoint :=
  (2*x.1*y.1,2*(x.2*y.1+x.1*y.2)-(16/3)*x.1*y.1)

def rationalWord (s : Bool) : List (Fin 5) → QPoint
  | [] => (1/2,4/3)
  | i::is => qStar (statePair s i) (rationalWord s is)

def qMean (x y : QPoint) : QPoint :=
  (probability*x.1+(1-probability)*y.1,probability*x.2+(1-probability)*y.2)

def pointOf (ns : List ℕ) : QPoint :=
  let args := expand ordinaryTypes ns
  qMean (rationalWord true args) (rationalWord false args)

def atLength (q : QPoint) (t : ℝ) := (q.2 : ℝ)-(q.1:ℝ)*t

theorem word_rat (s : Bool) (is : List (Fin 5)) :
    wordLabel s is = ⟨(rationalWord s is).1,(rationalWord s is).2⟩ := by
  induction is with
  | nil => norm_num [wordLabel,identityLabel,rationalWord]
  | cons i is ih =>
    rw [wordLabel,ih]
    simp [rationalWord,qStar,star,join,generator]

theorem point_exact (ns : List ℕ) (t : ℝ) :
    let is := expand ordinaryTypes ns
    let m := mean probability (wordLabel true is) (wordLabel false is)
    m.height-m.weight*t = atLength (pointOf ns) t := by
  simp only [word_rat,mean,pointOf,qMean,atLength]
  push_cast; rfl

/-- An integer or rational point below the upper chord. -/
def chordCheck (p l r : QPoint) : Bool :=
  decide (l.1 < r.1 ∧ l.1 ≤ p.1 ∧ p.1 ≤ r.1 ∧
    (r.1-l.1)*p.2 ≤ (r.1-p.1)*l.2+(p.1-l.1)*r.2)

theorem below_chord {p l r : QPoint} (h : chordCheck p l r = true) (t : ℝ) :
    atLength p t ≤ max (atLength l t) (atLength r t) := by
  obtain ⟨lt,hlo,hhi,bill⟩ := of_decide_eq_true h
  have lp : 0 ≤ (p.1:ℝ)-l.1 := sub_nonneg.mpr (by exact_mod_cast hlo)
  have pr : 0 ≤ (r.1:ℝ)-p.1 := sub_nonneg.mpr (by exact_mod_cast hhi)
  have lr : 0 < (r.1:ℝ)-l.1 := sub_pos.mpr (by exact_mod_cast lt)
  have b := (Rat.cast_le (K := ℝ)).mpr bill
  push_cast at b
  let M := max (atLength l t) (atLength r t)
  have left : atLength l t ≤ M := le_max_left _ _
  have right : atLength r t ≤ M := le_max_right _ _
  apply le_of_mul_le_mul_left (a := (r.1:ℝ)-l.1) _ lr
  have htot := add_le_add (mul_le_mul_of_nonneg_left left pr) (mul_le_mul_of_nonneg_left right lp)
  change _ ≤ ((r.1:ℝ)-l.1)*M
  unfold atLength at htot ⊢
  linarith only [htot,b]

end DistinctCycleLengths.V2.TwoState
