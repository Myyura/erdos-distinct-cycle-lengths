module
public import DistinctCycleLengths.EffectiveBounds
public import Mathlib.Data.Nat.Sqrt

/-! A rational approximation to C itself. The square root used by the
algorithm is integer square root, evaluated after rational scaling. -/
@[expose] public section
namespace DistinctCycleLengths

def rationalRoot (q : ℚ) (d : ℕ) : ℚ := (Nat.sqrt ⌊q*(d:ℚ)^2⌋₊ : ℚ)/d

set_option maxHeartbeats 600000 in
theorem rationalRoot_bounds {q : ℚ} (hq : 0 ≤ q) {d : ℕ} (hd : 0 < d) :
    (rationalRoot q d : ℝ) ≤ Real.sqrt q ∧ Real.sqrt q < rationalRoot q d + 1/(d:ℝ) := by
  let N := ⌊q*(d:ℚ)^2⌋₊
  let r := N.sqrt
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have qr : (0:ℝ) ≤ q := by exact_mod_cast hq
  have flq : (N:ℚ) ≤ q*(d:ℚ)^2 := Nat.floor_le (mul_nonneg hq (sq_nonneg _))
  have fl : (N:ℝ) ≤ (q:ℝ)*(d:ℝ)^2 := by exact_mod_cast flq
  have frq : q*(d:ℚ)^2 < N+1 := Nat.lt_floor_add_one _
  have fr : (q:ℝ)*(d:ℝ)^2 < N+1 := by exact_mod_cast frq
  have lower : (r:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have upper : (N:ℝ)+1 ≤ ((r:ℝ)+1)^2 := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)
  let x := Real.sqrt q * d
  have xx : x^2 = (q:ℝ)*d^2 := by rw [show x^2=(Real.sqrt q)^2*(d:ℝ)^2 from mul_pow ..,Real.sq_sqrt qr]
  have x0 : 0 ≤ x := mul_nonneg (Real.sqrt_nonneg _) dp.le
  have lo : (r:ℝ) ≤ x := (sq_le_sq₀ (Nat.cast_nonneg r) x0).mp (xx ▸ lower.trans fl)
  have hi : x < (r:ℝ)+1 := (sq_lt_sq₀ x0 (by positivity)).mp (xx ▸ fr.trans_le upper)
  have isRoot : (rationalRoot q d : ℝ) = (r:ℝ)/d := by simp [rationalRoot,r,N]
  rw [isRoot,← add_div,div_le_iff₀ dp,lt_div_iff₀ dp]
  exact ⟨lo,hi⟩

def searchCoefficient (p : ℕ) : ℚ :=
  rationalRoot (searchSquaredCoefficient (3*p+2)) (3*(p+1))

theorem coefficient_search_error
    (explicit : ∀ {k : ℕ}, 4≤k → Paper.meshGap k ≤ (14+8*Real.log k)/k) (p : ℕ) :
    (searchCoefficient p : ℝ) ≤ sharpCoefficient ∧
    sharpCoefficient - searchCoefficient p ≤ 1/((p:ℝ)+1) := by
  let q := searchSquaredCoefficient (3*p+2)
  let d := 3*(p+1)
  have dp : 0 < d := by dsimp [d]; positivity
  obtain ⟨q0,low,err⟩ := squared_search_spec explicit (3*p+2)
  change (0:ℝ)≤q at q0
  obtain ⟨bot,top⟩ := rationalRoot_bounds (show 0 ≤ q by exact_mod_cast q0) dp
  have sqc : Real.sqrt q ≤ sharpCoefficient := (Real.sqrt_le_iff).mpr ⟨coefficient_bounds.1,low⟩
  have c1 : 1 ≤ sharpCoefficient := (Real.one_le_sqrt.mpr (by norm_num)).trans sqrt_two_le_coefficient
  have mul := mul_nonneg (sub_nonneg.mpr sqc) (show 0 ≤ sharpCoefficient+Real.sqrt q-1 by
    linarith only [c1,Real.sqrt_nonneg q])
  have sd : sharpCoefficient - Real.sqrt q ≤ sharpCoefficient^2 - q := by nlinarith only [mul,Real.sq_sqrt q0]
  refine ⟨bot.trans sqc,?_⟩
  have de : (d:ℝ)=3*((p:ℝ)+1) := by simp [d]
  have eb : sharpCoefficient^2-q ≤ 2/(d:ℝ) := by
    convert err using 2
    push_cast
    dsimp [d,q]
    push_cast
    ring
  have den : 2/(d:ℝ)+1/(d:ℝ) = 1/((p:ℝ)+1) := by rw [de]; field_simp; ring
  change sharpCoefficient-(rationalRoot q d:ℝ) ≤ _
  linarith only [top,sd,eb,den]

end DistinctCycleLengths
