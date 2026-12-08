module
public import DistinctCycleLengths.V2K14Row

/-! Three affine segments can have one uniform marginal. This lets the
seven prescribed cycle marginals of a tetrahedron use rational data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Mixture
open Set MeasureTheory V2Affine
open scoped ENNReal
noncomputable section

theorem swap (w a b : ℝ) : intervalLaw w a b = intervalLaw w b a := by
  simp [intervalLaw, min_comm, max_comm, abs_inv, abs_sub_comm]

private theorem ordered (w a b : ℝ) (hw : 0 ≤ w) (hab : a < b) :
    intervalLaw w a b = ENNReal.ofReal (w/(b-a)) • volume.restrict (Ico a b) := by
  unfold intervalLaw
  rw [min_eq_left hab.le, max_eq_right hab.le, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab)),
    smul_smul, ← ENNReal.ofReal_mul hw, ← div_eq_mul_inv, restrict_Ioo_eq_restrict_Ico]

theorem sorted_mix {a b c r s t : ℝ} (hab : a < b) (hbc : b < c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (same : r/(b-a) = s/(c-b)) :
    intervalLaw r a b + intervalLaw s b c + intervalLaw t c a = intervalLaw (r+s+t) a c := by
  have hac := hab.trans hbc
  have balance : r/(b-a) + t/(c-a) = (r+s+t)/(c-a) := by
    field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hbc.ne', sub_ne_zero.mpr hac.ne'] at same ⊢
    nlinarith only [same]
  have join : (volume : Measure ℝ).restrict (Ico a b) + volume.restrict (Ico b c) =
      volume.restrict (Ico a c) := by
    rw [← Ico_union_Ico_eq_Ico hab.le hbc.le, Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico]
  rw [ordered _ _ _ hr hab, ordered _ _ _ hs hbc, swap t c a, ordered _ _ _ ht hac,
    ordered _ _ _ (by positivity) hac, ← same, ← smul_add, join, ← add_smul,
    ← ENNReal.ofReal_add (div_nonneg hr (sub_nonneg.mpr hab.le)) (div_nonneg ht (sub_nonneg.mpr hac.le)),
    balance]

end
def sorted (a b c r s t l h m : ℚ) : Prop :=
  a = l ∧ c = h ∧ a < b ∧ b < c ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ r/(b-a) = s/(c-b) ∧ r+s+t = m

instance (a b c r s t l h m : ℚ) : Decidable (sorted a b c r s t l h m) := by
  unfold sorted; infer_instance

def cert (a b c r s t l h m : ℚ) : Bool :=
  decide (sorted a b c r s t l h m) || decide (sorted b c a s t r l h m) ||
  decide (sorted c a b t r s l h m) || decide (sorted c b a s r t l h m) ||
  decide (sorted a c b t s r l h m) || decide (sorted b a c r t s l h m)

noncomputable def band (w a b : ℚ) := intervalLaw (w:ℝ) (tick*a) (tick*b)

private theorem sorted_sound {a b c r s t l h m : ℚ} (ok : sorted a b c r s t l h m) :
    band r a b + band s b c + band t c a = band m l h := by
  obtain ⟨rfl,rfl,hab,hbc,hr,hs,ht,same,rfl⟩ := ok
  have pos : 0 < tick := by norm_num [tick]
  have ratio : (r:ℝ)/((b:ℝ)-a) = (s:ℝ)/(c-b) := by exact_mod_cast same
  unfold band
  push_cast
  apply sorted_mix (mul_lt_mul_of_pos_left (by exact_mod_cast hab) pos)
    (mul_lt_mul_of_pos_left (by exact_mod_cast hbc) pos) (by exact_mod_cast hr) (by exact_mod_cast hs)
    (by exact_mod_cast ht)
  rwa [← mul_sub, ← mul_sub, mul_comm tick, mul_comm tick, div_mul_eq_div_div, div_mul_eq_div_div, div_left_inj' pos.ne']

theorem cert_sound {a b c r s t l h m : ℚ} (ok : cert a b c r s t l h m = true) :
    band r a b + band s b c + band t c a = band m l h := by
  simp only [cert, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (((((q|q)|q)|q)|q)|q)
  · exact sorted_sound q
  · rw [← sorted_sound q]; ac_rfl
  · rw [← sorted_sound q]; ac_rfl
  · rw [← sorted_sound q]
    unfold band
    rw [swap s (tick*c) (tick*b), swap r (tick*b) (tick*a), swap t (tick*a) (tick*c)]; ac_rfl
  · rw [← sorted_sound q]
    unfold band
    rw [swap t (tick*a) (tick*c), swap s (tick*c) (tick*b), swap r (tick*b) (tick*a)]; ac_rfl
  · rw [← sorted_sound q]
    unfold band
    rw [swap r (tick*b) (tick*a), swap t (tick*a) (tick*c), swap s (tick*c) (tick*b)]; ac_rfl

end DistinctCycleLengths.V2K14.Mixture
