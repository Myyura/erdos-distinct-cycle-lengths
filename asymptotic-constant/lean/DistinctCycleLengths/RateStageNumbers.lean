module
public import DistinctCycleLengths.RateScaleBounds

/-! The growing-rank and tilted-overlap bounds use only fixed powers of k.
The exponential coordinate cutoff contributes a uniform O(1/k²) loss. -/
@[expose] public section
namespace DistinctCycleLengths.RateList
open Finset PackingGeom
open scoped Classical
noncomputable section

theorem geom_tail {k Q : ℕ} (hQ : 2 ≤ Q) :
    (1-theta Q)^(k*Q) ≤ Real.exp (-(k:ℝ)) := by
  have q0 : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have q1 : 1 ≤ (Q:ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have ht : theta Q ≤ 1 := div_le_one_of_le₀ q1 q0.le
  have h := Real.add_one_le_exp (-(theta Q))
  calc
    _ ≤ Real.exp (-(theta Q))^(k*Q) := pow_le_pow_left₀ (sub_nonneg.mpr ht) (by linarith) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; unfold theta; field_simp

namespace OrderScales
variable {n k : ℕ} (O : OrderScales n k)
include O

theorem growth_bounds :
    1 ≤ root n ∧ (8:ℝ) ≤ root n ∧ 0 < Real.sqrt n ∧ 0 < (budgetCount n k:ℝ) := by
  have p := O.power_le_root (show 1 ≤ 200 by omega)
  have kk : 300 ≤ (k:ℝ) := by exact_mod_cast O.k_large
  have sp := Real.sqrt_pos.mpr (show 0 < (n:ℝ) by exact_mod_cast O.n_pos)
  exact ⟨by simp only [pow_one] at p; linarith,by simp only [pow_one] at p; linarith,sp,sp.trans_le O.budget_bounds.2.2.2.1⟩

theorem tilt_bounds {Q : ℕ} (q2 : 2 ≤ Q) (qMin : Real.sqrt n/(k:ℝ)^2 ≤ Q) :
    Real.exp (Real.log n/48)*(((k^6:ℕ):ℝ)^2*theta Q) ≤ (root n^20)⁻¹ ∧
    Real.exp (Real.log n/48)*(((k^6:ℕ):ℝ)^2/budgetCount n k) ≤ (root n^20)⁻¹ ∧
    2*Real.sqrt n*((((k^6:ℕ):ℝ)+1)^2*((root n^20)⁻¹)^2) ≤ ((k:ℝ)^90)⁻¹ := by
  let x := root n
  have x1 : 1 ≤ x := O.growth_bounds.1
  have x8 : 8 ≤ x := O.growth_bounds.2.1
  have x0 : 0 < x := by linarith
  have hpos := O.growth_bounds.2.2.2
  have q0 : (0:ℝ)<Q := by exact_mod_cast (show 0 < Q by omega)
  have k0 := O.k_pos
  have ks := O.k_one
  have hq := (div_le_iff₀ (sq_pos_of_pos k0)).mp qMin
  rw [O.sqrt_eq] at hq
  have small {a : ℕ} (ha : a ≤ 200) : (k:ℝ)^a ≤ x^3 :=
    (O.power_le_root ha).trans (by simpa using pow_le_pow_right₀ x1 (show 1 ≤ 3 by omega))
  have qpow : (k:ℝ)^12*x^21 ≤ Q := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos k0)).mp
    have m := mul_le_mul_of_nonneg_right (small (show 14 ≤ 200 by omega)) (pow_nonneg x0.le 21)
    change x^24 ≤ (Q:ℝ)*k^2 at hq
    linarith only [m,hq]
  have bpow : (k:ℝ)^12*x^21 ≤ budgetCount n k := by
    have m := mul_le_mul_of_nonneg_right (small (show 12 ≤ 200 by omega)) (pow_nonneg x0.le 21)
    have hb := O.budget_bounds.2.2.2.1; rw [O.sqrt_eq] at hb
    change x^24 ≤ _ at hb; linarith only [m,hb]
  change x*(_*theta Q) ≤ (x^20)⁻¹ ∧ x*(_/_) ≤ (x^20)⁻¹ ∧ _ ≤ _
  push_cast
  refine ⟨?_,?_,?_⟩
  · unfold theta; field_simp; linarith only [qpow]
  · field_simp; linarith only [bpow]
  · rw [O.sqrt_eq]; change 2*x^24*(((k:ℝ)^6+1)^2*((x^20)⁻¹)^2) ≤ _
    have k6 := one_le_pow₀ ks (n := 6)
    have a : ((k:ℝ)^6+1)^2 ≤ 4*(k:ℝ)^12 := by nlinarith [sq_nonneg ((k:ℝ)^6-1)]
    have b : 8*(k:ℝ)^102 ≤ x^16 := by
      calc
        _ ≤ x*x := mul_le_mul x8 (O.power_le_root (by omega)) (pow_nonneg k0.le _) x0.le
        _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ x1 (by omega)
    field_simp
    nlinarith only [b,mul_le_mul_of_nonneg_right a (pow_nonneg k0.le 90)]

theorem tickets_and_error {Q m q : ℕ} (q2 : 2 ≤ Q) (qMin : Real.sqrt n/(k:ℝ)^2 ≤ Q)
    (qMax : (Q:ℝ) ≤ 8*Real.sqrt n) (edges : m ≤ 4*k^2) (cycles : q ≤ k^2) :
    (∀ z : Sample m (k*Q), q+ticket (unitBudget n k) z ≤ k^6) ∧
    (m:ℝ)*(1-theta Q)^(k*Q)+(2*m+(q:ℝ)^2)*theta Q+((k^6:ℕ):ℝ)^2/budgetCount n k ≤ 1/k := by
  let s := Real.sqrt n
  let v := unitBudget n k
  let H := budgetCount n k
  have k0 := O.k_pos
  have k1 := O.k_one
  have K : 300 ≤ (k:ℝ) := by exact_mod_cast O.k_large
  have qpos : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have mB : (m:ℝ) ≤ 4*(k:ℝ)^2 := by exact_mod_cast edges
  have qB : (q:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast cycles
  have s0 : 0 < s := O.growth_bounds.2.2.1
  have vp := O.budget_bounds.1
  have vl := O.budget_bounds.2.1
  have hH : s ≤ H := O.budget_bounds.2.2.2.1
  have hHp : 0 < (H:ℝ) := s0.trans_le hH
  have hq := (div_le_iff₀ (sq_pos_of_pos k0)).mp qMin
  change s ≤ (Q:ℝ)*k^2 at hq
  have th : theta Q ≤ (k:ℝ)^2/s := by unfold theta; apply (div_le_div_iff₀ qpos s0).mpr; linarith only [hq]
  constructor
  · intro z
    have raw := (ticket_cost v vp z).2
    have lenB : (∑ a, len z a) ≤ m*(k*Q) := by
      have h := sum_le_sum (s := univ) (f := len z) (g := fun _ => k*Q) (fun e _ => (z e).isLt)
      simpa [len] using h
    have up := (div_le_div_of_nonneg_right (show ((∑ a, len z a : ℕ):ℝ) ≤ (m:ℝ)*(k*Q) by exact_mod_cast lenB) (Nat.cast_nonneg v))
    have w : (m:ℝ)*(k*Q)/v ≤ 64*(k:ℝ)^4 := by
      apply (div_le_iff₀ (show 0 < (v:ℝ) by exact_mod_cast vp)).mpr
      have down := (div_le_iff₀ (show 0 < 2*(k:ℝ) by positivity)).mp vl
      have zz := mul_le_mul mB (mul_le_mul_of_nonneg_left qMax k0.le) (by positivity) (by positivity)
      have vv := mul_le_mul_of_nonneg_left down (show 0 ≤ 32*(k:ℝ)^3 by positivity)
      change s ≤ (v:ℝ)*(2*k) at down
      change (m:ℝ)*(k*Q) ≤ 4*(k:ℝ)^2*(k*(8*s)) at zz
      change 32*(k:ℝ)^3*s ≤ 32*(k:ℝ)^3*((v:ℝ)*(2*k)) at vv
      linarith only [zz,vv]
    have k4 : 1 ≤ (k:ℝ)^4 := one_le_pow₀ k1
    have k24 := pow_le_pow_right₀ k1 (show 2 ≤ 4 by omega)
    have k2 : 66 ≤ (k:ℝ)^2 := by nlinarith only [K,mul_le_mul_of_nonneg_right k1 k0.le]
    have pow := mul_le_mul_of_nonneg_right k2 (pow_nonneg k0.le 4)
    exact_mod_cast (show (q:ℝ)+ticket v z ≤ (k:ℝ)^6 by linarith only [qB,raw,up,w,k4,k24,pow])
  · have tail := geom_tail (k := k) q2
    have taylor := Real.pow_div_factorial_le_exp (k:ℝ) k0.le 4
    norm_num at taylor
    have e : Real.exp (-(k:ℝ)) ≤ 24/(k:ℝ)^4 := by
      rw [Real.exp_neg,← one_div]
      apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos k0 _)).mpr
      linarith only [taylor]
    have tr := mul_le_mul mB (tail.trans e) (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ Q by omega)) qpos.le)) _) (by positivity)
    have tg : (m:ℝ)*(1-theta Q)^(k*Q) ≤ 96/(k:ℝ)^2 := by
      apply tr.trans_eq; field_simp; norm_num
    have sumB : 2*(m:ℝ)+(q:ℝ)^2 ≤ 9*(k:ℝ)^4 := by
      nlinarith only [mB,qB,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q) qB 2,pow_le_pow_right₀ k1 (show 2 ≤ 4 by omega)]
    have cg : (2*(m:ℝ)+(q:ℝ)^2)*theta Q ≤ 9*(k:ℝ)^6/s := by
      apply (mul_le_mul sumB th (show 0 ≤ theta Q by unfold theta; positivity) (by positivity)).trans_eq; ring
    have bg : (((k^6:ℕ):ℝ)^2/H) ≤ (k:ℝ)^12/s := by
      push_cast; rw [← pow_mul]; exact div_le_div_of_nonneg_left (by positivity) s0 hH
    have a : 96/(k:ℝ)^2 ≤ (1/2)/k := by field_simp; linarith only [K]
    have b : 9*(k:ℝ)^6/s+(k:ℝ)^12/s ≤ (1/2)/k := by
      rw [← add_div]; apply (div_le_div_iff₀ s0 k0).mpr
      have z := O.power_le_sqrt (show 14 ≤ 200 by omega)
      change (k:ℝ)^14 ≤ s at z
      have cmp := pow_le_pow_right₀ k1 (show 7 ≤ 13 by omega)
      have large := mul_le_mul_of_nonneg_right K (pow_nonneg k0.le 13)
      nlinarith only [z,cmp,large,pow_nonneg k0.le 13]
    change _+_+_/(H:ℝ) ≤ _
    calc
      _ ≤ 96/(k:ℝ)^2+(9*(k:ℝ)^6/s+(k:ℝ)^12/s) := by linarith only [tg,cg,bg]
      _ ≤ (1/2)/(k:ℝ)+(1/2)/k := add_le_add a b
      _ = _ := by ring

end OrderScales
end
end DistinctCycleLengths.RateList
