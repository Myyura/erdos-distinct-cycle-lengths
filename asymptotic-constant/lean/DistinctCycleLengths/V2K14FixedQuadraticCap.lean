module
public import DistinctCycleLengths.V2K14FixedRawControls
public import DistinctCycleLengths.CurrentLedgerPartition
public import DistinctCycleLengths.V2K14FixedFineBounds

/-! The native register test bounds every point of a quadratic interval.
Its middle Bernstein control can be below zero at a thin interior maximum
of the fixed load; the squared-discriminant test retains this case exactly. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual Set

theorem copositive {a b c u v : ℝ} (ha : 0≤a) (hc : 0≤c)
    (hm : 0≤b ∨ b^2≤a*c) (hu : 0≤u) (hv : 0≤v) : 0 ≤ a*u^2+2*b*u*v+c*v^2 := by
  rcases hm with hb|hb
  · positivity
  · by_cases zero : a=0
    · subst a
      have beq : b=0 := by nlinarith only [hb,sq_nonneg b]
      rw [beq]; positivity
    · have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm zero)
      have square : 0≤(a*u+b*v)^2+(a*c-b^2)*v^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _))
      apply nonneg_of_mul_nonneg_right _ ha'
      nlinarith only [square]

private theorem bound_quadratic (A B C U d l h z : ℝ)
    (hd : 0<d) (width : l<h) (hx : l≤d*z) (hy : d*z≤h)
    (a b c : ℝ)
    (ea : a = U*(2*d^2)-10*(2*(A*d^2+B*d*l+C*l^2)))
    (eb : b = U*(2*d^2)-10*(2*A*d^2+B*d*(l+h)+2*C*l*h))
    (ec : c = U*(2*d^2)-10*(2*(A*d^2+B*d*h+C*h^2)))
    (ha : 0≤a) (hc : 0≤c) (hm : 0≤b ∨ b^2≤a*c) :
    10*(A+B*z+C*z^2) ≤ U := by
  have nonneg := copositive ha hc hm (sub_nonneg.mpr hy) (sub_nonneg.mpr hx)
  have factor : a*(h-d*z)^2+2*b*(h-d*z)*(d*z-l)+c*(d*z-l)^2 =
      (U-10*(A+B*z+C*z^2))*(2*d^2*(h-l)^2) := by rw [ea,eb,ec]; ring
  rw [factor] at nonneg
  have pos : 0 < 2*d^2*(h-l)^2 := by have := sub_pos.mpr width; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left nonneg pos)

noncomputable def Knot.coord (k : Knot) : ℝ := (k.numerator : ℝ)/k.denominator

noncomputable def Knot.time (k : Knot) : ℝ := 33323*k.coord/50000

noncomputable def Knot.value (k : Knot) (t : ℝ) :=
  ((k.coeff.1:ℝ)+k.coeff.2.1*(50000*t/33323)+k.coeff.2.2*(50000*t/33323)^2)/(10^22:ℝ)

def rawSpan (s : Sweep) (j : Nat) := Ioo (s.knot j).time (s.knot (j+1)).time

theorem raw_geometry (s : Sweep) (cap : Nat → Nat) (j : Nat) (ok : rawOK s cap j) :
    0<(s.knot j).denominator ∧ 0<(s.knot (j+1)).denominator ∧
    (s.knot j).time < (s.knot (j+1)).time ∧ coarseCell (s.knot j)<15365 ∧
    leftEdge (coarseCell (s.knot j)) ≤ (s.knot j).time ∧
    (s.knot (j+1)).time ≤ leftEdge (coarseCell (s.knot j)+1) := by
  simp only [rawOK,decide_eq_true_eq] at ok
  obtain ⟨h1,h2,less,k,hl,hh,_,_,_⟩ := ok
  let x := s.knot j
  let y := s.knot (j+1)
  have xd : 0<(x.denominator:ℝ) := by exact_mod_cast h1
  have yd : 0<(y.denominator:ℝ) := by exact_mod_cast h2
  have coords : x.coord < y.coord := (div_lt_div_iff₀ xd yd).mpr (by exact_mod_cast less)
  have high : (320:ℝ)*y.numerator ≤ ((coarseCell x:ℝ)+1)*y.denominator := by exact_mod_cast hh
  have low : (coarseCell x:ℝ)*x.denominator ≤ 320*x.numerator := by exact_mod_cast hl
  refine ⟨h1,h2,?_,k,?_,?_⟩
  · change 33323*x.coord/50000 < 33323*y.coord/50000
    linarith only [coords]
  · change leftEdge (coarseCell x) ≤ x.time
    unfold leftEdge cellWidth Knot.time Knot.coord
    field_simp
    linarith only [low]
  · change y.time ≤ leftEdge (coarseCell x+1)
    unfold leftEdge cellWidth Knot.time Knot.coord
    push_cast
    field_simp
    linarith only [high]

theorem raw_value_le (s : Sweep) (cap : Nat → Nat) (j : Nat) (ok : rawOK s cap j)
    {t : ℝ} (ht : t∈rawSpan s j) : (s.knot j).value t ≤ (cap (coarseCell (s.knot j)):ℝ)/10^23 := by
  let x := s.knot j
  let y := s.knot (j+1)
  let z := 50000*t/33323
  obtain ⟨lower,upper⟩ := ht
  change 33323*x.coord/50000 < t at lower
  change t < 33323*y.coord/50000 at upper
  have hx : x.coord ≤ z := by dsimp [z]; linarith only [lower]
  have hy : z ≤ y.coord := by dsimp [z]; linarith only [upper]
  simp only [rawOK,decide_eq_true_eq] at ok
  obtain ⟨hdx,hdy,less,_,_,_,ha,hc,hm⟩ := ok
  have xd : 0 < (x.denominator:ℝ) := by exact_mod_cast hdx
  have yd : 0 < (y.denominator:ℝ) := by exact_mod_cast hdy
  let d : ℝ := x.denominator*y.denominator
  let l : ℝ := x.numerator*y.denominator
  let h : ℝ := y.numerator*x.denominator
  have hh : l<h := by dsimp [l,h,x,y]; exact_mod_cast less
  have hlo : l ≤ d*z := by
    have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ xd).mp hx) yd.le
    dsimp [l,d]; linarith only [b]
  have hhi : d*z ≤ h := by
    have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ yd).mp hy) xd.le
    dsimp [h,d]; linarith only [b]
  let p := rawControls x y
  let level := (cap (coarseCell x):Int)*p.1
  let a := level-10*p.2.1
  let b := level-10*p.2.2.1
  let c := level-10*p.2.2.2
  have nonneg : (0:ℝ)≤a ∧ (0:ℝ)≤c ∧ (0≤(b:ℝ) ∨ (b:ℝ)^2≤(a:ℝ)*c) := by
    exact_mod_cast (show (0:ℤ)≤a ∧ (0:ℤ)≤c ∧ (0≤b ∨ b^2≤a*c) from ⟨ha,hc,hm⟩)
  have q := bound_quadratic x.coeff.1 x.coeff.2.1 x.coeff.2.2 (cap (coarseCell x))
    d l h z (mul_pos xd yd) hh hlo hhi a b c (by dsimp [a,level,p,rawControls,d,l]; push_cast; ring)
    (by dsimp [b,level,p,rawControls,d,l,h]; push_cast; ring)
    (by dsimp [c,level,p,rawControls,d,h]; push_cast; ring) nonneg.1 nonneg.2.1 nonneg.2.2
  change ((x.coeff.1:ℝ)+x.coeff.2.1*z+x.coeff.2.2*z^2)/(10^22:ℝ) ≤ (cap (coarseCell x):ℝ)/10^23
  linarith only [q]

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
