module
public import DistinctCycleLengths.V2K14Sweep

/-! Transfer from rounded integer bands to the actual Lebesgue cycle
measure on the length axis. Endpoints, including descending affine
coordinates, are treated before rounding the densities upward. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14
open Certificate MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

def interval (b : Band) := Set.Ico (tick*b.lo) (tick*b.hi)
def coeff (b : Band) := ENNReal.ofReal ((b.mass:ℝ)/budget)
def upperMeasure (b : Band) := coeff b • volume.restrict (interval b)
def density (b : Band) := (interval b).indicator (fun _ => coeff b)

private theorem coeff_calc (M W H : ℝ) (hw : 0 < W)
    (hh : M*16000000*100000 ≤ H*((10:ℝ)^23*33323*W)) :
    M/10^23 * ((33323/16000000:ℝ)*W)⁻¹ ≤ H/100000 := by
  field_simp
  linarith only [hh]

private theorem upper_coeff (r : SixRow) (s : Finset (Fin 6))
    (ne : endpoint r.start s ≠ endpoint r.finish s) :
    r.weight * |(tick*endpoint r.finish s-tick*endpoint r.start s)⁻¹| ≤ ((r.upper s).mass:ℝ)/budget := by
  let a := endpoint r.start s
  let b := endpoint r.finish s
  let w := max a b - min a b
  have pos : 0 < w := by dsimp [w,a,b]; omega
  let D := Q*33323*w
  have dpos : 0 < D := by dsimp [D,Q]; positivity
  let N := r.mass*16000000*budget
  have num : N ≤ ((N+D)/D)*D := by
    have q := Nat.div_add_mod (N+D) D
    have rem := Nat.mod_lt (N+D) dpos
    rw [Nat.mul_comm ((N+D)/D) D]
    omega
  have physical : |tick*b-tick*a| = tick*(w:ℝ) := by
    dsimp [w]
    rw [Nat.cast_sub (min_le_max ..), ← mul_sub, abs_mul, abs_of_nonneg (by norm_num [tick] : 0≤tick)]
    rcases le_total a b with h|h
    · simp [h, sub_nonneg.mpr (Nat.cast_le.mpr h : (a:ℝ) ≤ b)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
      simp [h, neg_sub]
  change (r.mass:ℝ)/Q * |(tick*b - tick*a)⁻¹| ≤ (((N+D)/D:ℕ):ℝ)/budget
  rw [abs_inv, physical]
  have numr : (r.mass:ℝ)*16000000*budget ≤ (((N+D)/D:ℕ):ℝ)*(Q*33323*(w:ℝ)) := by
    exact_mod_cast num
  have wp : 0 < (w:ℝ) := by exact_mod_cast pos
  simp only [Q, tick, budget, Nat.cast_pow, Nat.cast_ofNat] at numr ⊢
  exact coeff_calc _ _ _ wp numr

theorem band_le (r : SixRow) {s : Finset (Fin 6)} (ne : endpoint r.start s ≠ endpoint r.finish s) :
    r.band s ≤ upperMeasure (r.upper s) := by
  have hw : 0 ≤ r.weight := by unfold SixRow.weight; positivity
  have ht : 0 ≤ tick := by norm_num [tick]
  have boundary : Set.Ioo (min (tick*endpoint r.start s) (tick*endpoint r.finish s))
      (max (tick*endpoint r.start s) (tick*endpoint r.finish s)) ⊆ interval (r.upper s) := by
    unfold interval SixRow.upper
    simp only [Nat.cast_min, Nat.cast_max, mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht]
    exact Ioo_subset_Ico_self
  unfold SixRow.band V2Affine.intervalLaw upperMeasure
  rw [smul_smul, ← ENNReal.ofReal_mul hw]
  intro t
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (upper_coeff r s ne)) (Measure.restrict_mono_set _ boundary _)

private theorem upper_density (bs : List Band) :
    (bs.map upperMeasure).sum = volume.withDensity ((bs.map density).sum) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hm : Measurable (density b) := measurable_const.indicator measurableSet_Ico
    rw [withDensity_add_left hm, ← ih]
    unfold density upperMeasure
    rw [withDensity_indicator (show MeasurableSet (interval b) from measurableSet_Ico), withDensity_const]

private theorem cell_iff (b : Band) (x : ℝ) (hx : 0 ≤ x) :
    x ∈ interval b ↔ b.active ⌊x/tick⌋₊ := by
  have ht : 0 < tick := by norm_num [tick]
  change (tick*b.lo ≤ x ∧ x < tick*b.hi) ↔ b.lo ≤ ⌊x/tick⌋₊ ∧ ⌊x/tick⌋₊ < b.hi
  rw [Nat.le_floor_iff (div_nonneg hx ht.le), Nat.floor_lt (div_nonneg hx ht.le),
    le_div_iff₀ ht, div_lt_iff₀ ht]
  simp only [mul_comm tick]

private theorem cell_density (bs : List Band) (x : ℝ) (hx : 0 ≤ x) :
    (bs.map density).sum x = ENNReal.ofReal ((height ⌊x/tick⌋₊ bs : ℝ)/budget) := by
  induction bs with
  | nil => simp [height]
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    by_cases hit : b.active ⌊x/tick⌋₊
    · have mem := (cell_iff b x hx).mpr hit
      rw [show height ⌊x/tick⌋₊ (b::bs) = b.mass + height ⌊x/tick⌋₊ bs by simp [height,hit]]
      simp [density, mem, coeff, add_div]
      exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    · have mem := mt (cell_iff b x hx).mp hit
      simp [density, mem, height, hit]

theorem upper_budget (bs : List Band) (limit : ∀ k, height k bs ≤ budget) :
    (bs.map upperMeasure).sum ≤ volume := by
  rw [upper_density]
  apply le_trans (withDensity_mono (g := 1) ?_) (by simp)
  apply Filter.Eventually.of_forall
  intro x
  change (bs.map density).sum x ≤ 1
  rcases le_or_gt 0 x with hx|hx
  · rw [cell_density bs x hx, ENNReal.ofReal_le_one, div_le_one (by norm_num [budget])]
    exact_mod_cast limit _
  · have off (b : Band) : x ∉ interval b := fun h =>
      (not_le_of_gt hx) ((mul_nonneg (by norm_num [tick]) (Nat.cast_nonneg b.lo)).trans h.1)
    have zero : (bs.map density).sum x = 0 := by
      clear limit
      induction bs with
      | nil => simp
      | cons b bs ih => simp [density, off, List.sum_cons, ih]
    simp [zero]

end
end DistinctCycleLengths.V2K14
