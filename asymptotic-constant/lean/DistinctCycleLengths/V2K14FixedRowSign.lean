module
public import DistinctCycleLengths.V2K14FixedPieceTest
public import DistinctCycleLengths.V2K14FixedQuadraticCap
public import DistinctCycleLengths.V2K14FixedNativeMeasure

/-! Each original fixed-row source has a nonnegative upper density, even
on intervals where one of the monomial coefficients is negative. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual Set Finset
noncomputable section

def evaluation (t : ℝ) : Coeff →+ ℝ where
  toFun c := ((c.1:ℝ)+c.2.1*(50000*t/33323)+c.2.2*(50000*t/33323)^2)/(10^22:ℝ)
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,Int.cast_add]; ring

private theorem controls_sign (x y : Knot) (u : Coeff) (t : ℝ)
    (xd : 0<(x.denominator:ℝ)) (yd : 0<(y.denominator:ℝ))
    (lo : x.time<t) (hi : t<y.time) (p : Int × Int × Int × Int) (ep : p = rawControls {x with coeff := u} y)
    (ha : 0≤p.2.1) (hc : 0≤p.2.2.2) (hm : 0≤p.2.2.1 ∨ p.2.2.1^2 ≤ p.2.1*p.2.2.2) :
    0 ≤ evaluation t u := by
  let z := 50000*t/33323
  let d : ℝ := x.denominator*y.denominator
  let l : ℝ := x.numerator*y.denominator
  let h : ℝ := y.numerator*x.denominator
  have hz1 : x.coord < z := by dsimp [Knot.time] at lo; dsimp [z]; linarith only [lo]
  have hz2 : z < y.coord := by dsimp [Knot.time] at hi; dsimp [z]; linarith only [hi]
  have left : l<d*z := by
    have b := mul_lt_mul_of_pos_right ((div_lt_iff₀ xd).mp hz1) yd
    dsimp [l,d]; linarith only [b]
  have right : d*z<h := by
    have b := mul_lt_mul_of_pos_right ((lt_div_iff₀ yd).mp hz2) xd
    dsimp [h,d]; linarith only [b]
  have signs : (0:ℝ)≤p.2.1 ∧ (0:ℝ)≤p.2.2.2 ∧
      (0≤(p.2.2.1:ℝ) ∨ (p.2.2.1:ℝ)^2≤(p.2.1:ℝ)*p.2.2.2) := by
    exact_mod_cast (show 0≤p.2.1 ∧ 0≤p.2.2.2 ∧ (0≤p.2.2.1 ∨ p.2.2.1^2 ≤ p.2.1*p.2.2.2)
      from ⟨ha,hc,hm⟩)
  have hsign := copositive signs.1 signs.2.1 signs.2.2 (sub_nonneg.mpr right.le) (sub_nonneg.mpr left.le)
  have eq : (p.2.1:ℝ)*(h-d*z)^2+2*p.2.2.1*(h-d*z)*(d*z-l)+p.2.2.2*(d*z-l)^2 =
    ((u.1:ℝ)+u.2.1*z+u.2.2*z^2)*(2*d^2*(h-l)^2) := by
    rw [ep]; dsimp [rawControls,l,h,d]; push_cast; ring
  rw [eq] at hsign
  have dpos : 0<d := mul_pos xd yd
  have width : 0<h-l := sub_pos.mpr (left.trans right)
  have pos : 0<2*d^2*(h-l)^2 := by positivity
  exact div_nonneg (nonneg_of_mul_nonneg_left hsign pos) (by norm_num)

theorem active_nonneg (s : Sweep) (n : Nat) (cap : Nat → Nat) (size : s.knots=n+1)
    (checks : ∀j<n, rawOK s cap j) (i j : Nat) (ok : pieceOK s i)
    (bound : j<n) (t : ℝ) (here : t∈rawSpan s j) :
    0 ≤ evaluation t (s.activeCoeff i j) := by
  let p := s.source i
  simp only [pieceOK,decide_eq_true_eq] at ok
  obtain ⟨_,limit,case⟩ := ok
  change 0≤evaluation t (if p.lo≤j ∧ j<p.hi then p.coeff else 0)
  split <;> rename_i active
  · have live : p.lo≤j ∧ j<p.hi := active
    have lo : p.lo<n := live.1.trans_lt bound
    have hi : p.hi<n+1 := size ▸ limit
    have mono := (ordered_times s n cap checks).monotone
    have xlt : (s.knot p.lo).time < t := (mono (show (⟨p.lo,by omega⟩:Fin (n+1)) ≤ ⟨j,by omega⟩ from live.1)).trans_lt here.1
    have ylt : t < (s.knot p.hi).time := here.2.trans_le (mono (show (⟨j+1,by omega⟩:Fin (n+1)) ≤ ⟨p.hi,hi⟩ from live.2))
    rcases case with simple|quad
    · have tpos : 0≤t := le_trans (by dsimp [Knot.time,Knot.coord]; positivity : 0≤(s.knot p.lo).time) xlt.le
      have a : (0:ℝ)≤p.coeff.1 := by exact_mod_cast simple.1
      have b : (0:ℝ)≤p.coeff.2.1 := by exact_mod_cast simple.2.1
      have c : (0:ℝ)≤p.coeff.2.2 := by exact_mod_cast simple.2.2
      change 0 ≤ ((p.coeff.1:ℝ)+p.coeff.2.1*(50000*t/33323)+p.coeff.2.2*(50000*t/33323)^2)/(10^22:ℝ)
      positivity
    · have xd : (0:ℝ)<(s.knot p.lo).denominator := by exact_mod_cast (raw_geometry s cap p.lo (checks _ lo)).1
      have pred : p.hi-1<n := by omega
      have heq : p.hi-1+1=p.hi := by omega
      have hden := (raw_geometry s cap (p.hi-1) (checks _ pred)).2.1
      rw [heq] at hden
      exact controls_sign (s.knot p.lo) (s.knot p.hi) p.coeff t xd (by exact_mod_cast hden) xlt ylt
        _ rfl quad.1 quad.2.1 quad.2.2
  · rw [map_zero]

end
end DistinctCycleLengths.V2K14.Ledger.FixedProfile
