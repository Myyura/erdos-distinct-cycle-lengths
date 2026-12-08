module
public import DistinctCycleLengths.V2RationalRounding
public import DistinctCycleLengths.V2RationalTables

/-! Finite rational submeasures of the geometric boxes. -/
@[expose] public section
namespace DistinctCycleLengths.V2.Rounding
open Finset MeasureTheory Set Filter
open MetricFamily
open scoped Classical ENNReal
noncomputable section

theorem box_mass_hasSum {m : ℕ} (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hp : ∀ᵐ x ∂μ, ∀ e, 0 < x e) {b : ℚ} (hb : 1 < b) :
    HasSum (fun a : Fin m → ℤ => μ.real (box b a)) (μ.real univ) := by
  have cover : (⋃ a : Fin m → ℤ, box b a) =ᵐ[μ] univ := by
    filter_upwards [hp] with x hx
    exact propext ⟨fun _ => trivial, fun _ => mem_iUnion.mpr (boxes_cover hb hx)⟩
  have tot : (∑' a : Fin m → ℤ, μ (box b a)) = μ univ := by
    rw [← measure_iUnion (boxes_disjoint hb) (measurable_box b),measure_congr cover]
  have hs := ENNReal.hasSum_toReal (tot ▸ measure_ne_top μ univ)
  rw [← ENNReal.tsum_toReal_eq (fun a => measure_ne_top μ (box b a)),tot] at hs
  exact hs

/-- Approximate a finite positive measure from below by finitely many
nonnegative rational bin masses. Zero-mass bins and edgeless types are allowed. -/
theorem finite_rational_masses {m : ℕ} (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hp : ∀ᵐ x ∂μ, ∀ e, 0 < x e) {b : ℚ} (hb : 1 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin m → ℤ)) (w : (Fin m → ℤ) → ℚ),
      (∀ a, 0 ≤ w a ∧ (w a : ℝ) ≤ μ.real (box b a)) ∧
      μ.real univ - ε < ∑ a ∈ S, (w a : ℝ) := by
  obtain ⟨S,hS⟩ := ((box_mass_hasSum μ hp hb).eventually_const_lt
    (sub_lt_self _ (half_pos hε))).exists
  let η := ε/(2*((S.card:ℝ)+1))
  have hη : 0 < η := by unfold η; positivity
  have choice (a : Fin m → ℤ) : ∃ q : ℚ, (0 ≤ q ∧ (q:ℝ) ≤ μ.real (box b a)) ∧
      μ.real (box b a) - η ≤ (q:ℝ) := by
    by_cases high : η ≤ μ.real (box b a)
    · obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn (sub_lt_self (μ.real (box b a)) hη)
      exact ⟨q,⟨by exact_mod_cast (sub_nonneg.mpr high).trans hlo.le,hhi.le⟩,hlo.le⟩
    · exact ⟨0,⟨le_rfl,by simp⟩,by simpa using sub_nonpos.mpr (le_of_not_ge high)⟩
  choose w hw using choice
  refine ⟨S,w,fun a => (hw a).1,?_⟩
  have lower := sum_le_sum (s := S) (fun a _ => (hw a).2)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at lower
  have loss : (S.card:ℝ)*η ≤ ε/2 := by
    unfold η
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem cost_of_boxes {m : ℕ} (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ]
    (hp : ∀ᵐ x ∂μ, ∀ e, 0 < x e) (hi : Integrable (lengthOn univ) μ)
    {b : ℚ} (hb : 1 < b) (S : Finset (Fin m → ℤ)) :
    (∑ a ∈ S, μ.real (box b a) * lengthOn univ (fun e => (↑(b^a e):ℝ))) ≤
    ∫ x, lengthOn univ x ∂μ := by
  let U := ⋃ a ∈ S, box b a
  calc
    _ ≤ ∑ a ∈ S, ∫ x in box b a, lengthOn univ x ∂μ := by
      apply sum_le_sum
      intro a _
      rw [← smul_eq_mul,← setIntegral_const]
      apply integral_mono_ae (integrable_const _) hi.integrableOn
      exact (ae_restrict_mem (measurable_box b a)).mono fun x hx => (box_lengths hb hx univ).1
    _ = ∫ x in U, lengthOn univ x ∂μ :=
      (integral_biUnion_finset S (fun a _ => measurable_box b a)
        (fun _ _ _ _ h => boxes_disjoint hb h) (fun _ _ => hi.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hi (hp.mono fun x hx => sum_nonneg fun e _ => (hx e).le)

/-- Bound the sum of the smoothed contributions from any finite selection
of boxes by the original cycle's load on one common test interval. -/
theorem box_kernel_sum_le {m : ℕ} (μ : Measure (Fin m → ℝ))
    {d : ℚ} (hd : 0 < d) (hd' : d < 1) {t : ℝ} (ht : 0 < t)
    (S : Finset (Fin m → ℤ)) (C : Finset (Fin m)) :
    (∑ a ∈ S, kernel d t (lengthOn C (fun e => (↑(((1+d^2)^a e):ℚ):ℝ))) *
      μ (box (1+d^2) a)) ≤ ENNReal.ofReal (1/((d:ℝ)*t)) *
        μ.map (lengthOn C) (window d t) := by
  let b := 1+d^2
  have hb : 1 < b := by unfold b; linarith [sq_pos_of_pos hd]
  let f (x : Fin m → ℝ) := (window d t).indicator (fun _ => ENNReal.ofReal (1/((d:ℝ)*t))) (lengthOn C x)
  calc
    _ ≤ ∑ a ∈ S, ∫⁻ x in box b a, f x ∂μ := by
      apply sum_le_sum
      intro a _
      rw [← Measure.restrict_apply_univ (s := box b a),← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) (measurable_box b a)] with x hx
      obtain ⟨h₁,h₂⟩ := box_lengths hb hx C
      exact kernel_bound (by exact_mod_cast hd) (by exact_mod_cast hd') ht h₁ (by simpa [b] using h₂)
    _ = ∫⁻ x in ⋃ a ∈ S, box b a, f x ∂μ := (lintegral_biUnion_finset
        (fun _ _ _ _ h => boxes_disjoint hb h) (fun a _ => measurable_box b a) f).symm
    _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      unfold f window
      rw [← lintegral_map (measurable_const.indicator measurableSet_Icc) (measurable_lengthOn C),
        lintegral_indicator_const measurableSet_Icc]

end
end DistinctCycleLengths.V2.Rounding
