module
public import DistinctCycleLengths.RateBudgetScale

/-! Floor losses, the budget-label margin and the rank of a retained stage. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Finset Mesh
open scoped Classical
noncomputable section

structure ScaleBounds (n k g Q : ℕ) (R M C w : ℝ) : Prop where
  denom_two : 2 ≤ Q
  denom_lower : Real.sqrt n/(k:ℝ)^2 ≤ Q
  denom_upper : (Q:ℝ) ≤ 8*Real.sqrt n
  mass : (Q:ℝ)*g*R ≤ 2*Real.sqrt n
  budget : (((Q:ℝ)^2*g^2*M)/(unitBudget n k)+Q*g*R)/(budgetCount n k) ≤ 1
  gain : Real.sqrt n*(C-w-20/k) ≤ (1-1/(k:ℝ))*Q*g*R

theorem scale_bounds {n k g : ℕ} (O : OrderScales n k) (hg : 0 < g) (gk : g ≤ k)
    {R M C w : ℝ} (P : Profile R M C w) (m0 : 0 ≤ M) (c2 : C ≤ 2) :
    ScaleBounds n k g (denominator n k g M) R M C w := by
  let s := Real.sqrt n
  let t := Real.sqrt M
  let z := 1-4/(k:ℝ)
  let Q := denominator n k g M
  let v := unitBudget n k
  let H := budgetCount n k
  have k0 := O.k_pos
  have kBig : 300 ≤ (k:ℝ) := by exact_mod_cast O.k_large
  have g0 : (0:ℝ) < g := by exact_mod_cast hg
  have gk' : (g:ℝ) ≤ k := by exact_mod_cast gk
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have tLo : 1/8 ≤ t := P.scale_lower
  have t4 : t ≤ 4 := P.scale_upper
  have t0 : 0 < t := by linarith
  have gt0 := mul_pos g0 t0
  have r0 := P.rank_nonneg
  have r8 := P.rank_upper
  have sBig : (k:ℝ)^3 ≤ s := O.power_le_sqrt (by omega)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s1 : 1 ≤ s := by simpa [s] using O.power_le_sqrt (show 0 ≤ 200 by omega)
  have z0 : 1/2 ≤ z := by dsimp [z]; have l := (div_le_iff₀ k0).mpr (show 4 ≤ (1/2:ℝ)*k by linarith); linarith
  have zp : 0 ≤ z := by linarith
  have z1 : z ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) k0.le)
  have qtop : (Q:ℝ) ≤ z*s/(g*t) := Nat.floor_le (div_nonneg (mul_nonneg zp s0) gt0.le)
  have qbot : z*s/(g*t) < (Q:ℝ)+1 := Nat.lt_floor_add_one _
  have top := (le_div_iff₀ gt0).mp qtop
  have bot := (div_lt_iff₀ gt0).mp qbot
  have zle := mul_le_of_le_one_left s0 z1
  have qMax : (Q:ℝ) ≤ 8*s := by
    have den : 1/8 ≤ (g:ℝ)*t := by nlinarith only [mul_le_mul g1 tLo (by norm_num : (0:ℝ)≤1/8) g0.le]
    nlinarith only [mul_le_mul_of_nonneg_left den (Nat.cast_nonneg (α := ℝ) Q),top,zle]
  have qMin : s/(k:ℝ)^2 ≤ (Q:ℝ) := by
    have small := mul_le_mul gk' t4 t0.le k0.le
    have bound := mul_le_mul_of_nonneg_left small (show 0 ≤ (Q:ℝ)+1 by positivity)
    have zk := mul_le_mul_of_nonneg_right z0 s0
    have four : s ≤ 8*(k:ℝ)*((Q:ℝ)+1) := by linarith only [bot,bound,zk]
    have ksq : 16*(k:ℝ) ≤ (k:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right kBig k0.le]
    have kBound : 16*(k:ℝ) ≤ s := ksq.trans ((pow_le_pow_right₀ O.k_one (show 2 ≤ 3 by omega)).trans sBig)
    apply (div_le_iff₀ (sq_pos_of_pos k0)).mpr
    nlinarith only [four,kBound,mul_le_mul_of_nonneg_right ksq (Nat.cast_nonneg (α := ℝ) Q)]
  have q2 : (2:ℝ) ≤ Q := by
    have h : (k:ℝ) ≤ s/(k:ℝ)^2 := (le_div_iff₀ (sq_pos_of_pos k0)).mpr (by linarith only [sBig])
    linarith
  have massRaw : (Q:ℝ)*g*R ≤ z*s*(R/t) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ t0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right top r0]
  have massLo : z*s*(R/t) - (g:ℝ)*R ≤ (Q:ℝ)*g*R := by
    have h := mul_le_mul_of_nonneg_right bot.le r0
    apply sub_le_iff_le_add.mpr
    rw [← mul_div_assoc]
    apply (div_le_iff₀ t0).mpr
    nlinarith only [h]
  have ratio2 := P.ratio_upper.trans c2
  change R/t ≤ 2 at ratio2
  have mass : (Q:ℝ)*g*R ≤ 2*s := by
    have lower := mul_le_mul_of_nonneg_left ratio2 (mul_nonneg zp s0)
    linarith only [massRaw,lower,zle]
  obtain ⟨vp,vlo,vhi,Hlo,HL⟩ := O.budget_bounds
  have vpos : 0 < (v:ℝ) := by exact_mod_cast vp
  have Hpos : 0 < (H:ℝ) := by change 0 < (budgetCount n k:ℝ); linarith [s1,Hlo]
  refine ⟨by exact_mod_cast q2,qMin,qMax,mass,?_,?_⟩
  · apply (div_le_one Hpos).mpr; apply le_trans _ HL
    have sq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg Q) gt0.le) top 2
    have t2 : t^2=M := Real.sq_sqrt m0
    have s2 : s^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
    have cost : (Q:ℝ)^2*g^2*M ≤ z*(n:ℝ) := by
      have zz := mul_le_mul_of_nonneg_left z1 zp
      have low := mul_le_mul_of_nonneg_right zz (Nat.cast_nonneg (α := ℝ) n)
      rw [mul_pow,mul_pow,mul_pow,t2,s2] at sq
      nlinarith only [sq,low]
    have vcap := (le_div_iff₀ k0).mp vhi
    change (v:ℝ)*k ≤ s at vcap
    have three : ((2*s+1)*v)*(k:ℝ) ≤ 3*(n:ℝ) := by
      have cmp := mul_le_mul_of_nonneg_left vcap (show 0 ≤ 2*s+1 by positivity)
      nlinarith only [cmp,s2,mul_nonneg (sub_nonneg.mpr s1) s0]
    change (Q:ℝ)^2*g^2*M/v+Q*g*R ≤ (n:ℝ)/v-1
    apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ vpos).mpr
    simp only [add_mul,div_mul_cancel₀ _ vpos.ne',one_mul]
    have bill := mul_le_mul_of_nonneg_right mass vpos.le
    have sub : (z*n)*k = (n:ℝ)*k-4*n := by dsimp [z]; field_simp
    apply (mul_le_mul_iff_left₀ k0).mp
    nlinarith only [mul_le_mul_of_nonneg_right cost k0.le,sub,three,mul_le_mul_of_nonneg_right bill k0.le,Nat.cast_nonneg (α := ℝ) n]
  · have scaled : s*(C-w)-8*s/k ≤ z*s*(R/t) := by
      have ratio := mul_le_mul_of_nonneg_left P.ratio_lower s0
      have err := mul_le_mul_of_nonneg_left ratio2 (show 0 ≤ 4*s/k by positivity)
      change s*(C-w) ≤ s*(R/t) at ratio
      dsimp [z]; simp only [div_eq_mul_inv] at ratio err ⊢; linarith only [ratio,err]
    have gs : (g:ℝ)*R ≤ 8*s/k := by
      apply (le_div_iff₀ k0).mpr
      have gR := mul_le_mul gk' r8 r0 k0.le
      have k2s := O.power_le_sqrt (show 2 ≤ 200 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right gR k0.le,k2s]
    have loss := div_le_div_of_nonneg_right mass k0.le
    change s*(C-w-20/k) ≤ (1-1/(k:ℝ))*Q*g*R
    have rem := div_nonneg s0 k0.le
    simp only [div_eq_mul_inv] at scaled massLo gs loss rem ⊢
    linarith only [scaled,massLo,gs,loss,rem]

end
end DistinctCycleLengths.RateList
