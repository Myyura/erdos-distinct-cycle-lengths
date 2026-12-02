module
public import DistinctCycleLengths.RateStageWeights

/-! The fallback meshes are chosen sufficiently fine to control cumulative
profit and sufficiently coarse to control cycle intersections in each round. -/
@[expose] public section
namespace DistinctCycleLengths.RateOrders
open Filter Finset
open scoped Topology Classical

theorem stage_den {k j : ℕ} (D : ℝ) (d1 : 1≤D) (k1 : 1≤(k:ℝ))
    (budget : D*(Real.log k+2)*2 ≤ Real.sqrt k) (jmax : (j:ℝ)+1 ≤ Real.log k+2) :
    let g := ⌊(k:ℝ)/(D*((j:ℝ)+1))⌋₊
    Real.sqrt k ≤ g ∧ (g:ℝ) ≤ k ∧ ((j:ℝ)+1)*g ≤ (k:ℝ)/D ∧
      (k:ℝ) ≤ 2*D*((j:ℝ)+1)*g := by
  let t := (j:ℝ)+1
  let g := ⌊(k:ℝ)/(D*t)⌋₊
  have t1 : 1≤t := by dsimp [t]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have den : 0<D*t := mul_pos (lt_of_lt_of_le zero_lt_one d1) (lt_of_lt_of_le zero_lt_one t1)
  have den1 : 1≤D*t := one_le_mul_of_one_le_of_one_le d1 t1
  have lo : (g:ℝ) ≤ (k:ℝ)/(D*t) := Nat.floor_le (div_nonneg (Nat.cast_nonneg _) den.le)
  have hi : (k:ℝ)/(D*t) < g+1 := Nat.lt_floor_add_one _
  have small : 2*(D*t) ≤ Real.sqrt k := by
    have v := mul_le_mul_of_nonneg_left jmax (zero_le_one.trans d1)
    change _*(t) ≤ _ at v
    linarith only [v,budget]
  have squ : (Real.sqrt k)^2=k := Real.sq_sqrt (Nat.cast_nonneg _)
  have root : 2*Real.sqrt k ≤ (k:ℝ)/(D*t) := by
    apply (le_div_iff₀ den).mpr
    nlinarith only [squ,mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (k:ℝ))]
  have sx := Real.one_le_sqrt.mpr k1
  have gp : Real.sqrt k ≤ g := by linarith only [hi,root,sx]
  have low := (le_div_iff₀ den).mp lo
  have upper := (div_lt_iff₀ den).mp hi
  refine ⟨gp,lo.trans (div_le_self (Nat.cast_nonneg _) den1),?_,?_⟩
  · apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one d1)).mpr
    linarith only [low] -- both products contain the same three factors
  · have g1 : (1:ℝ)≤g := sx.trans gp
    nlinarith only [upper,mul_nonneg (sub_nonneg.mpr g1) den.le]

theorem late_scale {k j g : ℕ} {D L x : ℝ} (d1 : 1≤D) (largeD : 192*L^2≤D)
    (xp : 0≤x) (g1 : (1:ℝ)≤g) (top : (k:ℝ)^2 ≤ 2*L^2*x*Real.log k)
    (size : Real.sqrt k ≤ g) (gk : (g:ℝ)≤k) (tj : ((j:ℝ)+1)*g ≤ (k:ℝ)/D) :
    ((j:ℝ)+1)*(g:ℝ)^2*Real.log 2 ≤ (x/48)*Real.log g := by
  have dp := lt_of_lt_of_le zero_lt_one d1
  have gp : 0<(g:ℝ) := lt_of_lt_of_le zero_lt_one g1
  have kp := gp.trans_le gk
  have logle := Real.log_le_log (Real.sqrt_pos.mpr kp) size
  rw [Real.log_sqrt kp.le] at logle
  have lg := Real.log_nonneg g1
  have log2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith
  have product := mul_le_mul ((le_div_iff₀ dp).mp tj) gk gp.le kp.le
  have sq : D*(((j:ℝ)+1)*(g:ℝ)^2) ≤ (k:ℝ)^2 := by nlinarith only [product]
  have lg2 : (k:ℝ)^2 ≤ 4*L^2*x*Real.log g := by
    nlinarith only [top,mul_le_mul_of_nonneg_left logle (mul_nonneg (sq_nonneg L) xp)]
  have weight := mul_le_mul_of_nonneg_left log2 (show 0≤((j:ℝ)+1)*(g:ℝ)^2 by positivity)
  apply (mul_le_mul_iff_right₀ dp).mp
  nlinarith only [mul_le_mul_of_nonneg_left weight dp.le,sq,lg2,
    mul_le_mul_of_nonneg_right largeD (mul_nonneg xp lg)]

/-- The cutoff is chosen once for L, before the integer input order. -/
structure StageSchedule (k minG : ℕ) (x δ c B : ℝ) where
  stages : ℕ
  bounded : stages ≤ k
  g : Fin stages → ℕ
  bounds : ∀ j, minG ≤ g j ∧ 1≤g j ∧ g j ≤ k
  tail : Real.exp (-(stages:ℝ)) ≤ 1/(k:ℝ)
  loss : ∑ j, stageWeight j.val/(g j:ℝ) ≤ 3/(k:ℝ)
  short : ∀ j, ((j.val:ℝ)+1)*g j ≤ x/48
  cases : ∀ j, (g j=k ∧
      ((j.val:ℝ)+1)*(max δ c*(k:ℝ)^2)*Real.log 2 ≤ (x/48)*Real.log k ∧
      ((j.val:ℝ)+1)*(k:ℝ)^2 ≤ (x/48)*(B*Real.log k)) ∨
      ((j.val:ℝ)+1)*(g j:ℝ)^2*Real.log 2 ≤ (x/48)*Real.log (g j)


end DistinctCycleLengths.RateOrders
