module
public import DistinctCycleLengths.Assembly
public import DistinctCycleLengths.Propagation

/-! Size of the cactus witnesses, and their surplus at all sufficiently large orders. -/
@[expose] public section
namespace DistinctCycleLengths
open Filter
open scoped Topology

theorem cactus_order_formula (r : ℕ) : 2 * cactusOrder r = r^2 + 5*r + 2 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [cactusOrder]; nlinarith

theorem minimum_order_le_cactus (r : ℕ) : leastOrder r ≤ cactusOrder r := by
  obtain ⟨G,hg,hd,hr,_⟩ := cactus_witness r
  exact Nat.sInf_le (show cactusOrder r ∈ realizableOrders r from ⟨G,hg,hd,hr⟩)

theorem cactus_asymptotic_lower {a : ℝ} (ha : a < Real.sqrt 2) :
    ∀ᶠ n in atTop, a < surplus n := by
  obtain ⟨b,hb,hb2⟩ := exists_between (max_lt ha (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  have hab := (le_max_left a 0).trans_lt hb
  have hb0 := (le_max_right a 0).trans_lt hb
  have gap : 0 < 2/(b*b)-1 := by
    have h := (Real.lt_sqrt hb0.le).mp hb2
    apply sub_pos.mpr
    exact (lt_div_iff₀ (mul_pos hb0 hb0)).mpr (by nlinarith)
  have grow : Tendsto (fun r : ℕ => (2/(b*b)-1) * (r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop gap
  have pack : ∀ᶠ r : ℕ in atTop, PackedAt 1 (1/b) r := by
    filter_upwards [grow.eventually_ge_atTop 7, eventually_ge_atTop 1] with r big hr
    obtain ⟨G,hg,hd,eqr,_⟩ := cactus_witness r
    refine ⟨cactusOrder r,G,hg,hd,?_,by simp [eqr]⟩
    have form : 2 * (cactusOrder r : ℝ) = (r:ℝ)^2 + 5*r + 2 := by exact_mod_cast cactus_order_formula r
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
    have scale := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) r)
    change (7:ℝ)*r ≤ ((2/(b*b)-1)*r)*r at scale
    have alg : 2*((1/b)*(r:ℝ))^2 = 2/(b*b)*(r:ℝ)^2 := by ring
    nlinarith
  apply eventual_lower_of_packed (by norm_num : 0 ≤ (1:ℝ)) (one_div_pos.mpr hb0) pack
  simpa using hab

theorem sqrt_two_le_coefficient : Real.sqrt 2 ≤ sharpCoefficient := by
  by_contra! bad
  obtain ⟨a,ha,ha'⟩ := exists_between bad
  obtain ⟨n,hn,h'n⟩ := ((cactus_asymptotic_lower ha').and (eventually_surplus_lt ha)).exists
  exact (lt_asymm hn h'n)

end DistinctCycleLengths
