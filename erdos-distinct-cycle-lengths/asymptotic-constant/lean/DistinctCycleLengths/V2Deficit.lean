module
public import DistinctCycleLengths.V2TwoState
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Products of labels, tilted two-state deficits and the exponential
envelope from Appendix B. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState
open Real
noncomputable section

def star := join 2 (16/3)
def twoSum := join 1 2
def identityLabel : Label := ⟨1/2,4/3⟩
def seriesLabel : Label := ⟨1,2⟩
def extraLabel : Label := ⟨1/4,5/6⟩

theorem label_algebra (x y z : Label) :
    star (star x y) z = star x (star y z) ∧ star identityLabel x = x ∧
    twoSum seriesLabel x = x ∧ twoSum x y = star (star x y) extraLabel := by
  cases x; cases y; cases z
  simp only [star,twoSum,identityLabel,seriesLabel,extraLabel,join,Label.mk.injEq]
  constructor
  · constructor <;> ring
  · exact ⟨⟨by ring,by ring⟩,⟨by ring,by ring⟩,⟨by ring,by ring⟩⟩

def deficit (a : ℝ) (x : Label) := 8/3 + a*log (1/(2*x.weight)) - x.height/x.weight

theorem deficit_eq {x : Label} (hx : 0 < x.weight) (a : ℝ) :
    deficit a x = 8/3 - a*log 2 - a*log x.weight - x.height/x.weight := by
  rw [deficit,log_div one_ne_zero (mul_ne_zero (by norm_num) hx.ne'),log_one,log_mul (by norm_num) hx.ne']; ring

theorem deficit_star {x y : Label} (hx : 0 < x.weight) (hy : 0 < y.weight) (a : ℝ) :
    deficit a (star x y) = deficit a x + deficit a y := by
  have pos : 0 < (star x y).weight := by change 0 < 2*x.weight*y.weight; positivity
  rw [deficit_eq pos,deficit_eq hx,deficit_eq hy]
  simp only [star,join,log_mul (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hx.ne') hy.ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne']
  field_simp
  ring

def mean (u : ℝ) (x y : Label) : Label :=
  ⟨u*x.weight+(1-u)*y.weight,u*x.height+(1-u)*y.height⟩

private theorem entropy_term {s W : ℝ} (hs : 0 < s) (hW : 0 < W) :
    s-W ≤ s*(log s-log W) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hW hs)) hs.le
  rw [log_div hW.ne' hs.ne'] at h
  have eq : s*(W/s-1)=W-s := by field_simp
  rw [eq] at h
  linarith

/-- The relative-entropy correction between the deficit of the mean
label and the size-biased average of the two deficits is nonnegative. -/
theorem mean_deficit {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ 1)
    {x y : Label} (hx : 0 < x.weight) (hy : 0 < y.weight) :
    u*x.weight*deficit a x + (1-u)*y.weight*deficit a y ≤
      (mean u x y).weight*deficit a (mean u x y) := by
  set W := (mean u x y).weight
  have eqW : W = u*x.weight+(1-u)*y.weight := rfl
  have pos : 0 < W := by
    rw [eqW]
    rcases eq_or_lt_of_le hu with eq|lt
    · simp [←eq,hy]
    · positivity [sub_nonneg.mpr hv]
  have equiv : W*deficit a (mean u x y) -
      (u*x.weight*deficit a x+(1-u)*y.weight*deficit a y) =
      a*(u*(x.weight*(log x.weight-log W))+(1-u)*(y.weight*(log y.weight-log W))) := by
    rw [deficit_eq pos,deficit_eq hx,deficit_eq hy]
    change W*(8/3-a*log 2-a*log W-(u*x.height+(1-u)*y.height)/W)-_ = _
    field_simp
    rw [eqW]
    ring
  have ent := add_le_add (mul_le_mul_of_nonneg_left (entropy_term hx pos) hu)
    (mul_le_mul_of_nonneg_left (entropy_term hy pos) (sub_nonneg.mpr hv))
  have balance : u*(x.weight-W)+(1-u)*(y.weight-W) = 0 := by rw [eqW]; ring
  rw [balance] at ent
  exact sub_nonneg.mp (equiv.symm ▸ mul_nonneg ha ent)

theorem log_covariance {u x y : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ u*x*(log x-(u*log x+(1-u)*log y))+(1-u)*y*(log y-(u*log x+(1-u)*log y)) := by
  have h : 0 ≤ (x-y)*(log x-log y) := by
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log hx h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hy h))
  convert mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv)) h using 1
  ring

/-- Tilted lower bounds for the two conditional deficits give an untilted
lower bound for the line that is actually charged to a graph. -/
theorem tilted_mean {a u tilt D : ℝ} {x y : Label} (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : 0 < x.weight) (hy : 0 < y.weight) (hl : 0 ≤ tilt)
    (h₁ : D+tilt*(log x.weight-(u*log x.weight+(1-u)*log y.weight)) ≤ deficit a x)
    (h₂ : D+tilt*(log y.weight-(u*log x.weight+(1-u)*log y.weight)) ≤ deficit a y) :
    D ≤ deficit a (mean u x y) := by
  have vu := sub_nonneg.mpr hv
  have wp : 0 < (mean u x y).weight := by
    change 0 < u*x.weight+(1-u)*y.weight
    rcases eq_or_lt_of_le hu with eq|lt
    · simp [←eq,hy]
    · positivity
  apply le_of_mul_le_mul_left (a := (mean u x y).weight) _ wp
  have l := (add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hx.le))
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg vu hy.le))).trans (mean_deficit ha hu hv hx hy)
  have cov := mul_nonneg hl (log_covariance hu hv hx hy)
  calc
    (mean u x y).weight * D ≤ u*x.weight*(D+tilt*(log x.weight-(u*log x.weight+(1-u)*log y.weight)))+
         (1-u)*y.weight*(D+tilt*(log y.weight-(u*log x.weight+(1-u)*log y.weight))) := by
           change (u*x.weight+(1-u)*y.weight)*D ≤ _
           linarith only [cov]
    _ ≤ _ := l

/-- The exponential envelope dominates a line once the untilted deficit
exceeds its threshold. This maximization holds for arbitrary positive slope. -/
theorem exponential_envelope {a c t : ℝ} {x : Label} (ha : 0 < a) (hx : 0 < x.weight)
    (hd : 8/3-a*log 2-c ≤ deficit a x) :
    x.height-x.weight*t ≤ a*exp ((c-t)/a-1) := by
  rw [deficit_eq hx] at hd
  have height : x.height ≤ (c-a*log x.weight)*x.weight := (div_le_iff₀ hx).mp (by linarith)
  let v := (c-t)/a-1-log x.weight
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp v) (mul_nonneg ha.le hx.le)
  have eq : a*x.weight*exp v = a*exp ((c-t)/a-1) := by
    rw [show v = (c-t)/a-1-log x.weight from rfl,exp_sub,exp_log hx]
    field_simp
  rw [eq] at h
  have left : a*x.weight*(v+1) = (c-a*log x.weight)*x.weight-x.weight*t := by
    dsimp [v]; field_simp; ring
  rw [left] at h
  linarith only [height,h]

def kappa : ℝ := 1699/2000
def beta : ℝ := 1557/2000
def alpha : ℝ := beta/kappa
noncomputable def temperature : ℝ := beta/log 2
def kernelThreshold : ℝ := (8/3)*(1-alpha)
noncomputable def kernelHeight (w : ℝ) := alpha*((8/3-kappa)*w-kappa*w*log w/log 2)

theorem temperature_pos : 0 < temperature := div_pos (by norm_num [beta]) (log_pos (by norm_num))

theorem kernel_deficit {w : ℝ} (hw : 0 < w) :
    deficit temperature ⟨w,kernelHeight w⟩ = kernelThreshold := by
  rw [deficit_eq hw]
  simp only [kernelThreshold,kernelHeight,temperature,alpha,beta,kappa]
  have nz : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp
  ring

/-- Addition of the tilted generators' intercept guarantees under every
finite common-state product. -/
def Tilted (u tilt D : ℝ) (x y : Label) : Prop :=
  D+tilt*(log x.weight-(u*log x.weight+(1-u)*log y.weight)) ≤ deficit temperature x ∧
  D+tilt*(log y.weight-(u*log x.weight+(1-u)*log y.weight)) ≤ deficit temperature y

theorem tilted_star {u tilt D₁ D₂ : ℝ} {x y z w : Label}
    (hx : 0 < x.weight) (hy : 0 < y.weight) (hz : 0 < z.weight) (hw : 0 < w.weight)
    (first : Tilted u tilt D₁ x y) (second : Tilted u tilt D₂ z w) :
    Tilted u tilt (D₁+D₂) (star x z) (star y w) := by
  have logs {b c : Label} (hb : 0 < b.weight) (hc : 0 < c.weight) :
      log (star b c).weight = log 2+log b.weight+log c.weight := by
    simp only [star,join,log_mul (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hb.ne') hc.ne',
      log_mul (by norm_num : (2:ℝ) ≠ 0) hb.ne']
  simp only [Tilted,logs hx hz,logs hy hw,deficit_star hx hz,deficit_star hy hw]
  exact ⟨by linarith only [first.1,second.1],by linarith only [first.2,second.2]⟩

theorem kernel_line {w t : ℝ} (hw : 0 < w) :
    kernelHeight w-w*t ≤ temperature*exp ((alpha*(8/3-kappa)-t)/temperature-1) := by
  apply exponential_envelope (x := ⟨w,kernelHeight w⟩) temperature_pos hw
  rw [kernel_deficit hw]
  unfold temperature kernelThreshold
  rw [div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  norm_num [alpha,beta,kappa]

end
end DistinctCycleLengths.V2.TwoState
