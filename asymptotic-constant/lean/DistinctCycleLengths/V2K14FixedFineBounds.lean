module
public import DistinctCycleLengths.V2K14FixedFineData
public import DistinctCycleLengths.CurrentResidualMeasure
public import DistinctCycleLengths.V2K14MovingWordSound

/-! The three integer control inequalities imply a pointwise inequality on
the entire open Bernstein interval, including points between the controls. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.FixedProfile
open CurrentResidual Set

def blend (x m y s : ℝ) := x*(1-s)^2 + 2*m*(1-s)*s + y*s^2

noncomputable def position (r : Row) (t : ℝ) := (t-(lower r:ℝ))/((upper r:ℝ)-(lower r:ℝ))

noncomputable def loadValue (p : FineRow) : ℝ := p.load/(movingScale:ℝ)

noncomputable def FineRow.upper (p : FineRow) (r : Row) (t : ℝ) :=
  let c := p.controls r
  blend ((c.1:ℝ)/controlDen) ((c.2.1:ℝ)/controlDen) ((c.2.2:ℝ)/controlDen) (position r t)

noncomputable def FineRow.native (p : FineRow) (t : ℝ) :=
  ((p.constant:ℝ) + p.linear * (50000*t/33323) + p.quadratic * (50000*t/33323)^2) / fixedScale

theorem checked_digit (r : Row) (p : FineRow) (ok : p.good r) :
    p.load = MovingHistogram.digit MovingHistogram.occupation p.cell := by
  simp only [FineRow.good,Bool.and_eq_true,decide_eq_true_eq] at ok
  have eq := ok.1.1.1.2.2.2
  have shift (w i : ℕ) : (w >>> (96*i)) % MovingHistogram.radix = MovingHistogram.digit w i := by
    simp [MovingHistogram.digit,MovingHistogram.radix,MovingHistogram.digitBits,Nat.shiftRight_eq_div_pow,pow_mul]
  exact eq.trans ((shift literalWord p.cell).trans (congrArg (fun w => MovingHistogram.digit w p.cell) literal_eq))

private theorem pos_range {r : Row} {t : ℝ} (h : t∈span r) :
    0 ≤ position r t ∧ position r t ≤ 1 := by
  have width : 0 < (upper r:ℝ) - lower r := sub_pos.mpr (h.1.trans h.2)
  exact ⟨div_nonneg (sub_nonneg.mpr h.1.le) width.le,(div_le_one width).mpr (sub_le_sub_right h.2.le _)⟩

private theorem polynomial_nonnegative {x m y s : ℝ} (hx : 0≤x) (hm : 0≤m) (hy : 0≤y)
    (hs : 0≤s) (h1 : s≤1) : 0≤blend x m y s := by
  unfold blend
  have : 0≤1-s := sub_nonneg.mpr h1
  positivity

private theorem polynomial_le {x m y s : ℝ} (hx : x≤1) (hm : m≤1) (hy : y≤1)
    (hs : 0≤s) (h1 : s≤1) : blend x m y s ≤ 1 := by
  unfold blend
  have cross : 0≤(1-s)*s := mul_nonneg (sub_nonneg.mpr h1) hs
  nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (1-s)),
    mul_le_mul_of_nonneg_right hm cross,mul_le_mul_of_nonneg_right hy (sq_nonneg s)]

private theorem control_real (p : FineRow) (z : ℕ) (n : ℤ) (ok : controlOK p.load z n) :
    0≤(n:ℝ)/controlDen ∧ (n:ℝ)/controlDen+loadValue p+(z:ℝ)/CurrentResidual.scale≤1 := by
  have h := of_decide_eq_true ok
  change 0 ≤ n ∧ (CurrentResidual.scale:Int)*n + (z + p.load*10^7:Nat)*controlDen ≤
    (CurrentResidual.scale:Int)*controlDen at h
  have hden : (0:ℝ)<controlDen := by norm_num [controlDen,nativeDen,CurrentResidual.scale,fixedScale]
  have b : (CurrentResidual.scale:ℝ)*n + ((z:ℝ) + p.load*10^7)*controlDen ≤
    (CurrentResidual.scale:ℝ)*controlDen := by exact_mod_cast h.2
  refine ⟨div_nonneg (by exact_mod_cast h.1) hden.le,?_⟩
  norm_num [controlDen,nativeDen,CurrentResidual.scale,fixedScale,movingScale,loadValue] at b ⊢
  linarith only [b]

private theorem residual_blend (r : Row) {t : ℝ} (ht : t∈span r) :
    (piece r).density t = blend ((r.left:ℝ)/CurrentResidual.scale) ((r.middle:ℝ)/CurrentResidual.scale)
      ((r.right:ℝ)/CurrentResidual.scale) (position r t) := by
  have nz : (upper r:ℝ) - lower r ≠ 0 := (sub_pos.mpr (ht.1.trans ht.2)).ne'
  rw [bernstein_density]
  unfold blend position
  field_simp [nz]
  ring

theorem fine_capacity (r : Row) (p : FineRow) (ok : p.good r) {t : ℝ} (h : t∈span r) :
    0 ≤ p.upper r t ∧ p.upper r t + loadValue p + (piece r).density t ≤ 1 := by
  simp only [FineRow.good,Bool.and_eq_true] at ok
  have left := control_real p r.left _ ok.1.1.2
  have mid := control_real p r.middle _ ok.1.2
  have right := control_real p r.right _ ok.2
  obtain ⟨hs,h1⟩ := pos_range h
  refine ⟨polynomial_nonnegative left.1 mid.1 right.1 hs h1,?_⟩
  have total := polynomial_le left.2 mid.2 right.2 hs h1
  rw [residual_blend r h]
  unfold FineRow.upper
  dsimp only
  unfold blend at total ⊢
  linarith only [total]

/-- The Bernstein evaluation is precisely the native monomial polynomial
in x=t/(33323/50000), with the original scale 10^22. -/
theorem native_eq_upper (r : Row) (p : FineRow) {t : ℝ} (ht : t∈span r) : p.native t = p.upper r t := by
  have nz : (upper r:ℝ) - lower r ≠ 0 := (sub_pos.mpr (ht.1.trans ht.2)).ne'
  have gap : (0:ℝ) < (r.hi:ℝ)-(r.lo:ℝ) := by
    have h := ht.1.trans ht.2
    norm_num [lower,upper,CurrentResidual.scale] at h
    linarith
  unfold FineRow.native FineRow.upper FineRow.controls blend position
  dsimp only
  push_cast
  norm_num [controlDen,nativeDen,CurrentResidual.scale,fixedScale,lower,upper]
  field_simp
  ring_nf

end DistinctCycleLengths.V2K14.Ledger.FixedProfile
