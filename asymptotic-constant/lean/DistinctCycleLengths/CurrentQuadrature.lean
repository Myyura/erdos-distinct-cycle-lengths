module
public import DistinctCycleLengths.CurrentCompletion

/-! Exact rational moments of the quadratic residual on one piece of the
certificate, including its completion credit and long-chain demand. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Set MeasureTheory
noncomputable section

/-- The three coefficients describe the residual in the actual length
coordinate t. The piece must be cut at any change of the station count. -/
structure QuadPiece where
  lo : ℚ
  hi : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  j : ℕ

namespace QuadPiece

def lowerKnot (j : ℕ) : ℚ := 2*((j:ℚ)+1)/3
private theorem cast_knot (j : ℕ) : ((lowerKnot j : ℚ):ℝ) = knot j := by
  simp [lowerKnot,knot]
def Fits (p : QuadPiece) : Prop := p.lo ≤ p.hi ∧
  (p.j = 0 ∨ lowerKnot p.j ≤ p.lo) ∧ p.hi ≤ lowerKnot (p.j+1)
instance (p : QuadPiece) : Decidable p.Fits := by unfold Fits; infer_instance

def density (p : QuadPiece) (t : ℝ) : ℝ := p.a+(p.b:ℝ)*t+(p.c:ℝ)*t^2
def moment (p : QuadPiece) (i : ℕ) : ℚ :=
  (p.hi^(i+1)-p.lo^(i+1))/((i:ℚ)+1)
def mass (p : QuadPiece) : ℚ := p.a*p.moment 0+p.b*p.moment 1+p.c*p.moment 2
def firstMoment (p : QuadPiece) : ℚ := p.a*p.moment 1+p.b*p.moment 2+p.c*p.moment 3
def credit (p : QuadPiece) : ℚ :=
  ((2+2*p.j/3)*p.mass-p.firstMoment)/2^p.j
def longDemand (p : QuadPiece) : ℚ := (p.j:ℚ)/2^p.j*p.mass

private theorem integrate_cubic (A B C D l r : ℝ) :
    (∫ t in l..r, A+B*t+C*t^2+D*t^3) =
      A*(r-l)+B*(r^2-l^2)/2+C*(r^3-l^3)/3+D*(r^4-l^4)/4 := by
  let f (t : ℝ) := A*t+B*t^2/2+C*t^3/3+D*t^4/4
  have deriv (t : ℝ) : HasDerivAt f (A+B*t+C*t^2+D*t^3) t := by
    convert ((((hasDerivAt_id t).const_mul A).add (((hasDerivAt_id t).pow 2).const_mul B |>.div_const 2)).add
      (((hasDerivAt_id t).pow 3).const_mul C |>.div_const 3) |>.add
      (((hasDerivAt_id t).pow 4).const_mul D |>.div_const 4)) using 1
    · rfl
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    ((show Continuous (fun t : ℝ => A+B*t+C*t^2+D*t^3) by fun_prop).intervalIntegrable ..)]
  dsimp [f]
  ring

theorem mass_exact (p : QuadPiece) :
    (∫ t in (p.lo:ℝ)..(p.hi:ℝ), p.density t) = (p.mass:ℝ) := by
  have eq := integrate_cubic p.a p.b p.c 0 p.lo p.hi
  simp only [zero_mul,add_zero] at eq
  simp only [density]
  rw [eq]
  norm_num [mass,moment]
  ring

theorem credit_exact (p : QuadPiece) (h : p.Fits) :
    (∫ t in (p.lo:ℝ)..(p.hi:ℝ), completionValue t*p.density t) = (p.credit:ℝ) := by
  have ordered : (p.lo:ℝ)≤p.hi := by exact_mod_cast h.1
  have lo : p.j=0 ∨ knot p.j ≤ (p.lo:ℝ) := h.2.1.imp_right fun h => by
    rw [← cast_knot]; exact_mod_cast h
  have hi : (p.hi:ℝ) ≤ knot (p.j+1) := by rw [← cast_knot]; exact_mod_cast h.2.2
  let u := (2+2*(p.j:ℝ)/3)/2^p.j
  let v := -1/(2:ℝ)^p.j
  let A := u*p.a
  let B := u*p.b+v*p.a
  let C := u*p.c+v*p.b
  let D := v*p.c
  calc
    _ = ∫ t in (p.lo:ℝ)..(p.hi:ℝ), A+B*t+C*t^2+D*t^3 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ordered]
      intro t ht
      change completionValue t * p.density t = _
      rw [(values_on_bin (lo.imp_right (fun l => l.trans ht.1)) (ht.2.trans hi)).1]
      simp only [binValue,density,A,B,C,D,v,u]
      ring
    _ = _ := by
      rw [integrate_cubic]
      norm_num [credit,mass,firstMoment,moment,A,B,C,D,u,v]
      ring

/-- Demand per unit residual equals j/2^j on a long bin. The endpoint
where the station count jumps is immaterial to the Lebesgue integral. -/
theorem demand_exact (p : QuadPiece) (h : p.Fits) (long : 2 ≤ p.j) :
    (∫ t in (p.lo:ℝ)..(p.hi:ℝ), (demandDensity t).toReal*p.density t) = (p.longDemand:ℝ) := by
  have ordered : (p.lo:ℝ) ≤ p.hi := by exact_mod_cast h.1
  have lo : knot p.j ≤ (p.lo:ℝ) := by
    rcases h.2.1 with z|l
    · omega
    · rw [← cast_knot]; exact_mod_cast l
  have hi : (p.hi:ℝ) ≤ knot (p.j+1) := by rw [← cast_knot]; exact_mod_cast h.2.2
  have cf : (∫ t in (p.lo:ℝ)..(p.hi:ℝ), (demandDensity t).toReal*p.density t) =
      ∫ t in (p.lo:ℝ)..(p.hi:ℝ), ((p.j:ℝ)/2^p.j)*p.density t := by
    rw [intervalIntegral.integral_of_le ordered,intervalIntegral.integral_of_le ordered]
    apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards [Measure.ae_ne volume (p.hi:ℝ)] with t ne ht
    have less : t < knot (p.j+1) := (lt_of_le_of_ne ht.2 ne).trans_le hi
    have upper : ⌊3*t/2⌋₊ < p.j+2 := (Nat.floor_lt' (by omega)).mpr (by
      unfold knot at less; push_cast at less ⊢; linarith)
    have lower : p.j+1 ≤ ⌊3*t/2⌋₊ := Nat.le_floor (by
      have hlt := lo.trans ht.1.le; unfold knot at hlt; push_cast; linarith)
    have idx : stationCount t=p.j := by unfold stationCount; omega
    simp [demandDensity,idx,longIntensity,div_eq_mul_inv]
  rw [cf,intervalIntegral.integral_const_mul,mass_exact]
  push_cast [longDemand]
  rfl

/-- The directed comparison used by a row of the rational verifier. -/
theorem directed (p : QuadPiece) (h : p.Fits) (floorCredit capDemand : ℚ)
    (hc : floorCredit ≤ p.credit) (hd : p.longDemand ≤ capDemand) (long : 2 ≤ p.j) :
    (floorCredit:ℝ) ≤ (∫ t in (p.lo:ℝ)..(p.hi:ℝ), completionValue t*p.density t) ∧
    (∫ t in (p.lo:ℝ)..(p.hi:ℝ), (demandDensity t).toReal*p.density t) ≤ capDemand := by
  rw [credit_exact p h,demand_exact p h long]
  exact ⟨by exact_mod_cast hc,by exact_mod_cast hd⟩

end QuadPiece
end
end DistinctCycleLengths.V2Completion
