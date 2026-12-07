module
public import DistinctCycleLengths.V2K14SphereSlice

/-! Integrating the sections of the full ball and its caps uses only
one-dimensional polynomial integrals in odd ambient dimension. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14Fixed.Sphere
open Finset Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def fullSq (u : ℝ) := (Ioo (-1:ℝ) 1).indicator (fun z => 1-z^2) u

def fullRegion (d : ℕ) := {p : ℝ × E d | p.1^2 + ‖p.2‖^2 < 1}

theorem full_measurable d : MeasurableSet (fullRegion d) :=
  measurableSet_lt (f := fun p : ℝ × E d => p.1^2+‖p.2‖^2) (by fun_prop) measurable_const

theorem full_preimage d : split ⁻¹' fullRegion d = ball (d+1) := by
  ext x
  change (split x).1^2 + ‖(split x).2‖^2 < 1 ↔ dist x 0 < 1
  rw [← split_norm,dist_zero_right]
  constructor <;> intro h
  · nlinarith only [h,norm_nonneg x]
  · nlinarith only [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖x‖)]

theorem full_section (d : ℕ) (u : ℝ) :
    Prod.mk u ⁻¹' fullRegion d = Metric.ball (0 : E d) (Real.sqrt (fullSq u)) := by
  ext z
  simp only [Set.mem_preimage,Metric.mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
  change u^2+‖z‖^2<1 ↔ ‖z‖^2<fullSq u
  by_cases h : u ∈ Ioo (-1:ℝ) 1
  · rw [fullSq,indicator_of_mem h]
    constructor <;> intro bound <;> linarith only [bound]
  · rw [fullSq,indicator_of_notMem h]
    simp only [(sq_nonneg ‖z‖).not_gt,iff_false,not_lt]
    have g : 1 ≤ u^2 := by
      by_contra! no
      exact h ⟨by nlinarith,by nlinarith⟩
    linarith only [g,sq_nonneg ‖z‖]

theorem full_nonneg (u : ℝ) : 0 ≤ fullSq u := by
  unfold fullSq
  by_cases h : u ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem h]
    exact (by nlinarith only [mul_pos (sub_pos.mpr h.2) (by linarith only [h.1] : 0<1+u)])
  · simp [h]

theorem section_nonneg {t : ℝ} (ht : 0 < t) (ho : t < 1) (u : ℝ) : 0 ≤ sectionSq t u := by
  have pos : 0 ≤ 1-t^2 := by nlinarith only [mul_pos (sub_pos.mpr ho) (by linarith only [ht] : 0<1+t)]
  unfold sectionSq
  split
  · exact div_nonneg (mul_nonneg (sq_nonneg _) pos) (sq_nonneg _)
  · split
    · rename_i h
      have up := ht.trans_le h.1
      nlinarith only [mul_pos (sub_pos.mpr h.2) (by linarith only [up] : 0<1+u)]
    · exact le_rfl

theorem sliced_volume {d k : ℕ} [Nontrivial (E d)] (hd : d = 2*k) (s : Set (ℝ × E d))
    (hs : MeasurableSet s) (f : ℝ → ℝ) (fn : ∀ x, 0 ≤ f x) (fi : Integrable fun x => (f x)^k)
    (slice : ∀ x, Prod.mk x ⁻¹' s = Metric.ball (0:E d) (Real.sqrt (f x))) :
    ((volume : Measure ℝ).prod (volume : Measure (E d))) s =
      ENNReal.ofReal (∫ x, (f x)^k) * volume (ball d) := by
  rw [Measure.prod_apply hs]
  simp_rw [slice]
  have calcVol (x : ℝ) : volume (Metric.ball (0:E d) (Real.sqrt (f x))) =
      ENNReal.ofReal ((f x)^k) * volume (ball d) := by
    rw [Measure.addHaar_ball volume _ (Real.sqrt_nonneg _),finrank_euclideanSpace, Fintype.card_fin,hd,
      pow_mul,Real.sq_sqrt (fn x)]
    rfl
  simp_rw [calcVol]
  rw [lintegral_mul_const' (volume (ball d)) (fun u => ENNReal.ofReal ((f u)^k)) (by exact measure_ball_lt_top.ne),
    ← ofReal_integral_eq_lintegral_ofReal fi (Filter.Eventually.of_forall fun x => pow_nonneg (fn x) _)]

theorem full_integral {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun x => (fullSq x)^k) ∧ (∫ x, (fullSq x)^k) = ∫ x in (-1:ℝ)..1, (1-x^2)^k := by
  have eq : (fun x => (fullSq x)^k) = (Ioo (-1:ℝ) 1).indicator (fun x => (1-x^2)^k) := by
    funext x
    by_cases h : x ∈ Ioo (-1:ℝ) 1 <;> simp [fullSq,h,hk]
  rw [eq]
  have c : Continuous (fun x : ℝ => (1-x^2)^k) := by fun_prop
  exact ⟨(integrable_indicator_iff measurableSet_Ioo).mpr (c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    by rw [integral_indicator measurableSet_Ioo,restrict_Ioo_eq_restrict_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]⟩

theorem section_integral {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : 0 < t) (ho : t < 1) :
    Integrable (fun x => (sectionSq t x)^k) ∧ (∫ x, (sectionSq t x)^k) =
      (∫ x in (0:ℝ)..t, (x^2*(1-t^2)/t^2)^k) + ∫ x in t..1, (1-x^2)^k := by
  let s := (Ioo 0 t).indicator (fun x => (x^2*(1-t^2)/t^2)^k)
  let q := (Ico t 1).indicator (fun x => (1-x^2)^k)
  have eq : (fun x => (sectionSq t x)^k) = fun x => s x + q x := by
    funext x
    by_cases hl : x ∈ Ioo 0 t
    · have hh : x ∉ Ico t 1 := fun h => hl.2.not_ge h.1
      simp [s,q,sectionSq,hl,hh]
    · by_cases hh : x ∈ Ico t 1 <;> simp [s,q,sectionSq,hl,hh,hk]
  have c : Continuous (fun x : ℝ => (x^2*(1-t^2)/t^2)^k) := by fun_prop (disch := positivity)
  have z : Continuous (fun x : ℝ => (1-x^2)^k) := by fun_prop
  have si : Integrable s := (integrable_indicator_iff measurableSet_Ioo).mpr (c.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have qi : Integrable q := (integrable_indicator_iff measurableSet_Ico).mpr (z.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  rw [eq]
  refine ⟨si.add qi,?_⟩
  rw [integral_add si qi]
  dsimp only [s,q]
  rw [integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ico,
    restrict_Ioo_eq_restrict_Ioc,restrict_Ico_eq_restrict_Ioc,
    intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ho.le]

end
end DistinctCycleLengths.V2K14Fixed.Sphere
