module
public import DistinctCycleLengths.RateStageOverlap
public import DistinctCycleLengths.Cactus
public import Mathlib.Algebra.Order.Floor.Ring

/-! The scale and edge-budget choices for a positive-profit mesh family.
All bounds keep the absolute slack independent of the stage denominator. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Mesh Finset
open scoped Classical
noncomputable section

def denominator (n k g : ℕ) (M : ℝ) :=
  ⌊(1-4/(k:ℝ))*Real.sqrt n / ((g:ℝ)*Real.sqrt M)⌋₊
def unitBudget (n k : ℕ) := ⌊Real.sqrt n/(k:ℝ)⌋₊
def budgetCount (n k : ℕ) := n / unitBudget n k

structure Profile (R M C w : ℝ) : Prop where
  scale_lower : 1/8 ≤ Real.sqrt M
  scale_upper : Real.sqrt M ≤ 4
  rank_nonneg : 0 ≤ R
  rank_upper : R ≤ 8
  ratio_lower : C-w ≤ R/Real.sqrt M
  ratio_upper : R/Real.sqrt M ≤ C

theorem profile_of_profit {R M C w : ℝ} (hc : 1 ≤ C) (hc2 : C ≤ 2) (r0 : 0 ≤ R) (m0 : 0 ≤ M)
    (w1 : w ≤ 1/2) (budget : R^2 ≤ C^2*M) (profit : C^2-w ≤ 2*R-M) :
    Profile R M C w := by
  have hc0 : 0 ≤ C := by linarith
  have cp : 1 ≤ C^2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hc]
  have c2 : C^2 ≤ 4 := by nlinarith [mul_self_le_mul_self hc0 hc2]
  have rlo : 1/4 ≤ R := by linarith
  have r2 : R^2 ≤ 4*M := budget.trans (mul_le_mul_of_nonneg_right c2 m0)
  have mpos : 0 < M := by nlinarith [sq_nonneg (R-1/4)]
  have s := Real.sqrt_pos.mpr mpos
  have s2 := Real.sq_sqrt m0
  have u : R ≤ C*Real.sqrt M := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hc0 s.le)
    rw [mul_pow,s2]; exact budget
  have s_lo : 1/8 ≤ Real.sqrt M := by nlinarith [mul_le_mul_of_nonneg_right hc2 s.le]
  have s_hi : Real.sqrt M ≤ 4 := by
    by_contra! bad
    have t := mul_lt_mul_of_pos_left bad s
    nlinarith only [profit,cp,w1,u,mul_le_mul_of_nonneg_right hc2 s.le,s2,t]
  have ru : R ≤ 8 := by nlinarith [mul_le_mul hc2 s_hi s.le (by norm_num : (0:ℝ)≤2)]
  refine ⟨s_lo,s_hi,r0,ru,?_,(div_le_iff₀ s).mpr u⟩
  let a := R/Real.sqrt M
  have a0 : 0 ≤ a := div_nonneg r0 s.le
  have eq : a*Real.sqrt M=R := div_mul_cancel₀ _ s.ne'
  have aa : 2*R-M ≤ a^2 := by nlinarith only [sq_nonneg (a-Real.sqrt M),eq,s2]
  have au : a ≤ C := (div_le_iff₀ s).mpr u
  change C-w ≤ a
  have t := mul_le_mul_of_nonneg_left (show 1 ≤ C+a by linarith) (sub_nonneg.mpr au)
  nlinarith only [t,aa,profit]

structure OrderScales (n k : ℕ) : Prop where
  k_large : 300 ≤ k
  growth : (k:ℝ)^200 ≤ Real.exp (Real.log n/48)
  n_pos : 0 < n

namespace OrderScales
variable {n k : ℕ} (L : OrderScales n k)
def root (n : ℕ) := Real.exp (Real.log n/48)

include L
theorem k_pos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := L.k_large; omega)
theorem k_one : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := L.k_large; omega)

theorem sqrt_eq : Real.sqrt n = (root n)^24 := by
  have hn : (0:ℝ)<n := by exact_mod_cast L.n_pos
  apply (Real.sqrt_eq_iff_eq_sq hn.le (by unfold root; positivity)).mpr
  rw [root, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  convert (Real.exp_log hn).symm using 2; ring

theorem power_le_root {a : ℕ} (ha : a ≤ 200) : (k:ℝ)^a ≤ root n :=
  (pow_le_pow_right₀ L.k_one ha).trans L.growth

theorem power_le_sqrt {a : ℕ} (ha : a ≤ 200) : (k:ℝ)^a ≤ Real.sqrt n := by
  have r1 : 1 ≤ root n := by simpa using L.power_le_root (show 0 ≤ 200 by omega)
  rw [L.sqrt_eq]
  exact (L.power_le_root ha).trans (by simpa using pow_le_pow_right₀ r1 (show 1 ≤ 24 by omega))

theorem budget_bounds :
    0 < unitBudget n k ∧ Real.sqrt n/(2*(k:ℝ)) ≤ unitBudget n k ∧
    (unitBudget n k:ℝ) ≤ Real.sqrt n/k ∧ Real.sqrt n ≤ budgetCount n k ∧
    (n:ℝ)/(unitBudget n k) - 1 ≤ budgetCount n k := by
  let s := Real.sqrt n
  have k0 := L.k_pos
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by have := L.k_large; omega)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sBig : (k:ℝ)^2 ≤ s := L.power_le_sqrt (by omega)
  have raw := Nat.lt_floor_add_one (s/k)
  have upper := Nat.floor_le (div_nonneg s0 k0.le)
  change s/k < (unitBudget n k:ℝ)+1 at raw
  change (unitBudget n k:ℝ) ≤ s/k at upper
  have half : s/(2*k) ≤ (unitBudget n k:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have rr := (div_lt_iff₀ k0).mp raw
    nlinarith only [rr,sBig,mul_le_mul_of_nonneg_right k2 k0.le]
  have sPos : 0 < s := lt_of_lt_of_le (sq_pos_of_pos k0) sBig
  have vpos : 0 < (unitBudget n k:ℝ) := (div_pos sPos (by positivity)).trans_le half
  have vpos' : 0 < unitBudget n k := by exact_mod_cast vpos
  have hn := Nat.mod_add_div n (unitBudget n k)
  have hm := Nat.mod_lt n vpos'
  have e : (n:ℝ) < (budgetCount n k+1:ℝ)*(unitBudget n k) := by
    have a : (n : ℝ) = (n % unitBudget n k:ℕ)+(unitBudget n k:ℝ)*(budgetCount n k) := by exact_mod_cast hn.symm
    have b : (n % unitBudget n k:ℕ) < (unitBudget n k:ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨vpos',half,upper,?_,?_⟩
  all_goals
    first
    | apply sub_le_iff_le_add.mpr; exact (div_le_iff₀ vpos).mpr (by linarith)
    | have ss : s*s = n := by simp [s,← sq]
      have up := (le_div_iff₀ k0).mp upper
      have vlo : 2*(unitBudget n k:ℝ) ≤ s := by nlinarith [mul_le_mul_of_nonneg_left k2 vpos.le]
      by_contra! bad
      have q := mul_le_mul_of_nonneg_right (show (budgetCount n k:ℝ)+1 ≤ s+1 by linarith) vpos.le
      have large : 2 ≤ s := by nlinarith only [sBig,mul_le_mul_of_nonneg_right k2 k0.le,k2]
      have a := mul_le_mul_of_nonneg_left vlo (show 0 ≤ s+1 by linarith)
      nlinarith only [e,q,a,ss,large,mul_nonneg (sub_nonneg.mpr large) s0]

end OrderScales
end
end DistinctCycleLengths.RateList
