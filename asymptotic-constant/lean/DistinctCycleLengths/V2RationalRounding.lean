module

public import DistinctCycleLengths.V2Packing
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! The geometric bins and capacity estimate in the proof of Theorem 5.4. -/
@[expose] public section
namespace DistinctCycleLengths.V2.Rounding
open MeasureTheory Set Finset
open MetricFamily
open scoped Classical ENNReal
noncomputable section

/-- Coordinate cells are indexed by vectors of integer exponents. -/
def box {m : ℕ} (b : ℚ) (a : Fin m → ℤ) : Set (Fin m → ℝ) :=
  {x | ∀ e, x e ∈ Ico ((b:ℝ)^a e) ((b:ℝ)^(a e+1))}

theorem measurable_box {m : ℕ} (b : ℚ) (a : Fin m → ℤ) : MeasurableSet (box b a) := by
  simp only [box,ofPred_forall]
  exact MeasurableSet.iInter fun e => (measurable_pi_apply e) measurableSet_Ico

theorem boxes_cover {m : ℕ} {b : ℚ} (hb : 1 < b) {x : Fin m → ℝ} (hx : ∀ e, 0 < x e) :
    ∃ a : Fin m → ℤ, x ∈ box b a := by
  have h (e : Fin m) := exists_mem_Ico_zpow (hx e) (show (1:ℝ)<b by exact_mod_cast hb)
  choose a ha using h
  exact ⟨a,ha⟩

theorem boxes_disjoint {m : ℕ} {b : ℚ} (hb : 1 < b) :
    Pairwise (fun a c : Fin m → ℤ => Disjoint (box b a) (box b c)) := by
  intro a c hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  funext e
  have h₁ := hx e
  have h₂ := hy e
  have strict := zpow_right_strictMono₀ (show (1:ℝ)<b by exact_mod_cast hb)
  apply le_antisymm
  · by_contra! bad
    exact h₂.2.not_ge ((strict.monotone (show c e + 1 ≤ a e by omega)).trans h₁.1)
  · by_contra! bad
    exact h₁.2.not_ge ((strict.monotone (show a e + 1 ≤ c e by omega)).trans h₂.1)

theorem box_lengths {m : ℕ} {b : ℚ} (hb : 1 < b) {a : Fin m → ℤ} {x : Fin m → ℝ}
    (hx : x ∈ box b a) (C : Finset (Fin m)) :
    lengthOn C (fun e => (↑(b ^ a e) : ℝ)) ≤ lengthOn C x ∧
    lengthOn C x ≤ b * lengthOn C (fun e => (↑(b ^ a e) : ℝ)) := by
  have hb' : (0:ℝ)<b := by exact_mod_cast (zero_lt_one.trans hb)
  simp only [lengthOn,Rat.cast_zpow,mul_sum]
  exact ⟨sum_le_sum fun e _ => (hx e).1,sum_le_sum fun e _ => by
    simpa [zpow_add_one₀ hb'.ne',mul_comm] using (hx e).2.le⟩

/-- Density from a unit-mass uniform common dilation on [1-d,1). -/
def kernel (d t s' : ℝ) : ℝ≥0∞ :=
  if t ∈ Ico ((1-d)*s') s' then ENNReal.ofReal (1/(d*s')) else 0

def window (d t : ℝ) : Set ℝ := Icc t ((1+d^2)*t/(1-d))

theorem kernel_bound {d t s s' : ℝ} (hd : 0<d) (hd' : d<1) (ht : 0<t)
    (hlo : s'≤s) (hhi : s≤(1+d^2)*s') :
    kernel d t s' ≤ (window d t).indicator (fun _ => ENNReal.ofReal (1/(d*t))) s := by
  by_cases support : t ∈ Ico ((1-d)*s') s'
  · have h₁ : s' ≤ t/(1-d) := (le_div_iff₀ (sub_pos.mpr hd')).mpr (by simpa [mul_comm] using support.1)
    have hmem : s ∈ window d t := ⟨support.2.le.trans hlo, hhi.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity))⟩
    simp only [kernel,support,ite_true,indicator_of_mem hmem]
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (mul_pos hd ht)
      (mul_le_mul_of_nonneg_left support.2.le hd.le))
  · simp [kernel,support]

theorem window_budget {d t : ℝ} (hd : 0<d) (hd' : d<1) (ht : 0<t) :
    ENNReal.ofReal (1/(d*t)) * volume (window d t) = ENNReal.ofReal ((1+d)/(1-d)) := by
  rw [window,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [(sub_pos.mpr hd').ne']
  ring

/-- A single original cycle measure may represent all cycles and graph types
with their multiplicities. Any correlated rounding satisfying the two length
bounds obeys the same uniform estimate after dilation. -/
theorem aggregate_kernel_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s s' : α → ℝ} (hs : Measurable s) (cap : μ.map s ≤ volume)
    {d t : ℝ} (hd : 0<d) (hd' : d<1) (ht : 0<t)
    (bounds : ∀ᵐ x ∂μ, s' x ≤ s x ∧ s x ≤ (1+d^2)*s' x) :
    (∫⁻ x, kernel d t (s' x) ∂μ) ≤ ENNReal.ofReal ((1+d)/(1-d)) := by
  calc
    _ ≤ ∫⁻ x, (window d t).indicator (fun _ => ENNReal.ofReal (1/(d*t))) (s x) ∂μ :=
      lintegral_mono_ae (bounds.mono fun _ h => kernel_bound hd hd' ht h.1 h.2)
    _ = ENNReal.ofReal (1/(d*t)) * μ.map s (window d t) := by
      unfold window
      rw [← lintegral_map (measurable_const.indicator measurableSet_Icc) hs,
        lintegral_indicator_const measurableSet_Icc]
    _ ≤ ENNReal.ofReal (1/(d*t)) * volume (window d t) :=
      mul_le_mul_right (cap _) _
    _ = _ := window_budget hd hd' ht

end
end DistinctCycleLengths.V2.Rounding
