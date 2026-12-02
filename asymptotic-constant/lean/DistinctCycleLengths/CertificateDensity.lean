module

public import DistinctCycleLengths.Certificate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The continuous length-axis measure of the Appendix A certificate. -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace DistinctCycleLengths.Certificate

noncomputable section

def Band.interval (b : Band) : Set ℝ := Ico (b.lo / 4800) (b.hi / 4800)
def Band.coeff (b : Band) : ℝ≥0∞ := ENNReal.ofReal ((b.mass : ℝ) / 7200000)
def Band.density (b : Band) := b.interval.indicator (fun _ => b.coeff)
def Band.measure (b : Band) := b.coeff • (volume.restrict b.interval)

private theorem measurable_band (b : Band) : Measurable b.density :=
  measurable_const.indicator measurableSet_Ico

def axisDensity (bs : List Band) : ℝ → ℝ≥0∞ := (bs.map Band.density).sum

theorem withDensity_axisDensity (bs : List Band) :
    volume.withDensity (axisDensity bs) = (bs.map Band.measure).sum := by
  induction bs with
  | nil => simp [axisDensity]
  | cons b bs ih =>
    change volume.withDensity (b.density + axisDensity bs) =
      b.measure + (bs.map Band.measure).sum
    rw [withDensity_add_left (measurable_band b), ih]
    unfold Band.density Band.measure
    rw [withDensity_indicator (show MeasurableSet b.interval from measurableSet_Ico), withDensity_const]

private theorem cell_membership (b : Band) (x : ℝ) (hx : 0 ≤ x) :
    x ∈ b.interval ↔ b.active ⌊4800*x⌋₊ := by
  have hp : 0 ≤ 4800*x := by positivity
  rw [Band.active, Nat.le_floor_iff hp, Nat.floor_lt hp]
  change (_ / 4800 ≤ x ∧ x < _ / 4800) ↔ _
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

private theorem density_cell (bs : List Band) (x : ℝ) (hx : 0 ≤ x) :
    axisDensity bs x = ENNReal.ofReal ((height ⌊4800*x⌋₊ bs : ℝ) / 7200000) := by
  induction bs with
  | nil => simp [axisDensity,height]
  | cons b bs ih =>
    change b.density x + axisDensity bs x = _
    rw [ih]
    by_cases hb : x ∈ b.interval
    · have ha := (cell_membership b x hx).mp hb
      rw [show height ⌊4800*x⌋₊ (b :: bs) = b.mass + height ⌊4800*x⌋₊ bs by simp [height, ha]]
      simp only [Band.density, Set.indicator_of_mem hb, Band.coeff, Nat.cast_add, add_div]
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    · have ha := mt (cell_membership b x hx).mpr hb
      simp [Band.density,hb,height,ha]

private theorem density_negative (bs : List Band) (x : ℝ) (hx : x < 0) :
    axisDensity bs x = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change b.density x + axisDensity bs x = 0
    have hn : x ∉ b.interval := fun h => (not_le_of_gt hx)
      (le_trans (by positivity : (0 : ℝ) ≤ b.lo / 4800) h.1)
    simp [Band.density, hn, ih]

theorem axis_density_le_one (x : ℝ) : axisDensity bands x ≤ 1 := by
  rcases le_or_gt 0 x with hx|hx
  · rw [density_cell bands x hx, ENNReal.ofReal_le_one]
    have h : (height ⌊4800*x⌋₊ bands : ℝ) ≤ 7200000 := by exact_mod_cast capacity _
    linarith
  · simp [density_negative bands x hx]

/-- The sum of the weighted length-interval measures is dominated on
every measurable set by Lebesgue measure. -/
theorem measure_capacity : (bands.map Band.measure).sum ≤ volume := by
  rw [← withDensity_axisDensity]
  simpa using withDensity_mono (μ := (volume : Measure ℝ)) (g := 1)
    (Filter.Eventually.of_forall axis_density_le_one)

/-- Rescaling an interval of edge parameters pushes uniform measure to
the rescaled length interval, dividing the density by the scale factor. -/
theorem pushforward_interval (u v a : ℝ) (ha : 0 < a) :
    (volume.restrict (Ico u v)).map (a * ·) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Ico (a*u) (a*v)) := by
  have he : (fun z : ℝ => a*z) ⁻¹' Ico (a*u) (a*v) = Ico u v := by
    ext z
    change (a*u ≤ a*z ∧ a*z < a*v) ↔ u ≤ z ∧ z < v
    rw [mul_le_mul_iff_right₀ ha, mul_lt_mul_iff_right₀ ha]
  rw [← he, ← Measure.restrict_map (measurable_const_mul a) measurableSet_Ico,
    Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]

def Row.u (r : Row) : ℝ := r.left / 80
def Row.v (r : Row) : ℝ := r.right / 80
def Row.w (r : Row) : ℝ := r.weight / 10000

/-- Cycle length before scaling, expressed in sixtieths. -/
def lengthFactor (g : Shape) (s : ℕ) : ℝ := lengthUnits g s / 60

private theorem unit_identities {g : Shape} {s m : ℕ} (hs : (s,m) ∈ spectrum g) :
    0 < lengthUnits g s ∧
      lengthUnits g s * g.edges.length = 60 * s * g.rank ∧
      (43200 / lengthUnits g s) * lengthUnits g s = 43200 := by
  have h := List.all_eq_true.mp (exact_units g) (s,m) hs
  simpa [and_assoc] using h

theorem lengthFactor_eq {g : Shape} {s m : ℕ} (hs : (s,m) ∈ spectrum g) :
    lengthFactor g s = s * (g.rank : ℝ) / g.edges.length := by
  have hn : 0 < g.edges.length := by cases g <;> decide
  have hh : (lengthUnits g s : ℝ) * g.edges.length = 60 * s * g.rank := by
    exact_mod_cast (unit_identities hs).2.1
  rw [eq_div_iff (by exact_mod_cast hn.ne' : (g.edges.length : ℝ) ≠ 0)]
  unfold lengthFactor
  linarith

def Row.band (r : Row) (sm : Nat × Nat) : Band :=
  let l := lengthUnits r.graph sm.1
  ⟨l*r.left, l*r.right, r.weight*sm.2*(43200/l)⟩

/-- The sum of the pushforwards of the row parameter measure, one per
cycle of the given size. The multiplicity and density are constant. -/
def Row.cycleMeasure (r : Row) (sm : Nat × Nat) : Measure ℝ :=
  ENNReal.ofReal ((sm.2 : ℝ)*r.w) •
    (volume.restrict (Ico r.u r.v)).map (lengthFactor r.graph sm.1 * ·)

theorem row_pushforward {r : Row} {sm : Nat × Nat} (hs : sm ∈ spectrum r.graph) :
    r.cycleMeasure sm = (r.band sm).measure := by
  obtain ⟨s,m⟩ := sm
  let l := lengthUnits r.graph s
  have hl : (0 : ℝ) < l := by exact_mod_cast (unit_identities hs).1
  have hc : ((43200/l : ℕ) : ℝ) * l = 43200 := by
    exact_mod_cast (unit_identities hs).2.2
  have hc' := (eq_div_iff hl.ne').mpr hc
  change ENNReal.ofReal ((m : ℝ)*r.w) •
    (volume.restrict (Ico r.u r.v)).map (((l : ℝ) / 60) * ·) = _
  rw [pushforward_interval _ _ _ (by positivity), smul_smul,
    ← ENNReal.ofReal_mul (show 0 ≤ (m : ℝ)*r.w by unfold Row.w; positivity)]
  unfold Band.measure Band.coeff Band.interval Row.band
  change ENNReal.ofReal _ • volume.restrict _ =
    ENNReal.ofReal (((r.weight*m*(43200/l) : ℕ) : ℝ)/7200000) •
      volume.restrict (Ico (((l*r.left : ℕ) : ℝ)/4800) (((l*r.right : ℕ) : ℝ)/4800))
  simp only [Nat.cast_mul, hc', Row.u, Row.v, Row.w]
  congr 2 <;> ring

set_option maxRecDepth 4000 in
/-- Actual cycle-length pushforwards of all five metric graphs are jointly
dominated by length measure. -/
theorem cycle_measure_capacity :
    (rows.flatMap (fun r => (spectrum r.graph).map r.cycleMeasure)).sum ≤ volume := by
  have he : rows.flatMap (fun r => (spectrum r.graph).map r.cycleMeasure) =
      bands.map Band.measure := by
    simp only [bands,List.map_flatMap,List.map_map]
    apply congrArg (List.flatMap · rows)
    funext r
    apply List.map_congr_left
    intro sm hm
    exact row_pushforward hm
  rw [he]
  exact measure_capacity

def Row.singleCycle (r : Row) (s : ℕ) : Measure ℝ :=
  ENNReal.ofReal r.w •
    (volume.restrict (Ico r.u r.v)).map (lengthFactor r.graph s * ·)

private theorem combine_copies (r : Row) (s m : ℕ) :
    (List.replicate m (r.singleCycle s)).sum = r.cycleMeasure (s,m) := by
  simp only [List.sum_replicate, Row.singleCycle, Row.cycleMeasure,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ m), ENNReal.ofReal_natCast]
  rw [← smul_assoc, nsmul_eq_mul]

private theorem enumerate_measures (r : Row) :
    ((cycleSizes r.graph).map r.singleCycle).sum =
      ((spectrum r.graph).map r.cycleMeasure).sum := by
  rw [((cycle_spectra r.graph).map r.singleCycle).sum_eq]
  unfold expandedSpectrum
  generalize spectrum r.graph = ts
  induction ts with
  | nil => rfl
  | cons sm ts ih =>
    obtain ⟨s,m⟩ := sm
    simp only [List.flatMap_cons,List.map_append,List.map_replicate,List.sum_append,
      List.map_cons,List.sum_cons,ih,combine_copies]

/-- Capacity after summing each individual canonical cycle trace once. -/
theorem enumerated_capacity :
    (rows.map (fun r => ((cycleSizes r.graph).map r.singleCycle).sum)).sum ≤ volume := by
  have he (rs : List Row) : (rs.map (fun r => ((cycleSizes r.graph).map r.singleCycle).sum)).sum =
      (rs.flatMap (fun r => (spectrum r.graph).map r.cycleMeasure)).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append]
      rw [ih, enumerate_measures r]
  exact (he rows).le.trans cycle_measure_capacity

def Row.rankIntegral (r : Row) : ℝ :=
  ∫ _z in r.u..r.v, (r.graph.rank : ℝ) * r.w

def Row.costIntegral (r : Row) : ℝ :=
  ∫ z in r.u..r.v, ((r.graph.rank : ℝ) * r.w) * z

private theorem row_valid (r : Row) (hr : r ∈ rows) : r.left ≤ r.right := by
  have h := List.all_eq_true.mp row_parameters.2 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.le

private theorem rank_integral_row (r : Row) (hr : r ∈ rows) :
    r.rankIntegral = (rankNum r : ℝ)/800000 := by
  simp [Row.rankIntegral, Row.u, Row.v, Row.w, rankNum, Nat.cast_sub (row_valid r hr)]
  ring

private theorem cost_integral_row (r : Row) (hr : r ∈ rows) :
    r.costIntegral = (costNum r : ℝ)/128000000 := by
  have h := Nat.pow_le_pow_left (row_valid r hr) 2
  unfold Row.costIntegral
  rw [intervalIntegral.integral_const_mul _ (fun z : ℝ => z), integral_id]
  simp [Row.u, Row.v, Row.w, costNum, Nat.cast_sub h]
  ring

private theorem sum_ratio (rs : List Row) (f : Row → ℝ) (n : Row → ℕ) (d : ℝ)
    (h : ∀ r ∈ rs, f r = (n r : ℝ)/d) :
    (rs.map f).sum = ((rs.map n).sum : ℝ)/d := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    rw [h r (by simp), ih (fun s hs => h s (by simp [hs]))]

theorem rank_integral : (rows.map Row.rankIntegral).sum = 969991 / (800000 : ℝ) := by
  rw [sum_ratio _ _ _ _ rank_integral_row, integrated_rank]
  norm_num

theorem cost_integral : (rows.map Row.costIntegral).sum = 614361 / (1024000 : ℝ) := by
  rw [sum_ratio _ _ _ _ cost_integral_row, integrated_cost]
  norm_num

theorem certificate_profit :
    4 * ((rows.map Row.rankIntegral).sum - (rows.map Row.costIntegral).sum) =
      49/20 + 687 / (6400000 : ℝ) := by
  rw [rank_integral, cost_integral]
  norm_num

theorem packing_efficiency :
    49 / (20 : ℝ) < (rows.map Row.rankIntegral).sum ^ 2 / (rows.map Row.costIntegral).sum := by
  rw [rank_integral, cost_integral]
  norm_num

end
end DistinctCycleLengths.Certificate

end
