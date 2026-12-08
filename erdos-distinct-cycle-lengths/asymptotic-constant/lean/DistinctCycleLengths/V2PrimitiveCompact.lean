module
public import DistinctCycleLengths.V2PriceLimit

/-! A common subsequential limit in the sense of a single free ultrafilter.
Only finitely many evaluations enter any fixed graph constraint. -/
@[expose] public section
namespace DistinctCycleLengths.V2
open Set Filter MeasureTheory
open scoped Topology Classical
noncomputable section

/-- Integral from the origin, extended constantly to the negative half-line. -/
def positivePrimitive (p : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..max x 0, p t

theorem positivePrimitive_estimates {p : ℝ → ℝ} (hc : Continuous p)
    (hp : ∀ x, 0 ≤ x → 0 ≤ p x ∧ p x ≤ 2) (hi : IntegrableOn p (Ioi 0)) :
    positivePrimitive p 0 = 0 ∧ Monotone (positivePrimitive p) ∧
    LipschitzWith 2 (positivePrimitive p) ∧
    ∀ x, 0 ≤ positivePrimitive p x ∧ positivePrimitive p x ≤ ∫ t in Ioi 0, p t := by
  have increments {x y : ℝ} (h : x ≤ y) :
      0 ≤ positivePrimitive p y - positivePrimitive p x ∧
      positivePrimitive p y - positivePrimitive p x ≤ 2*(y-x) := by
    have hab : max x 0 ≤ max y 0 := max_le_max_right _ h
    have diff : positivePrimitive p y - positivePrimitive p x =
        ∫ t in max x 0..max y 0, p t := by
      unfold positivePrimitive
      linarith only [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (0:ℝ) (max x 0) (μ := volume))
        (hc.intervalIntegrable (max x 0) (max y 0) (μ := volume))]
    rw [diff]
    have u := intervalIntegral.integral_mono_on (μ := volume) hab
      (hc.intervalIntegrable ..) (intervalIntegrable_const (b := max y 0)) (g := fun _ => (2:ℝ))
      (fun t ht => (hp t ((le_max_right _ _).trans ht.1)).2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at u
    have clip : max y 0-max x 0 ≤ y-x := by
      rcases le_total y 0 with hy|hy
      · rw [max_eq_right hy,max_eq_right (h.trans hy)]; linarith
      · rw [max_eq_left hy]; linarith [le_max_left x (0:ℝ)]
    exact ⟨intervalIntegral.integral_nonneg hab (fun t ht => (hp t ((le_max_right _ _).trans ht.1)).1),
      by linarith⟩
  refine ⟨by simp [positivePrimitive],fun _ _ h => sub_nonneg.mp (increments h).1, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_ofNat]
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (by linarith [(increments h).1]),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [(increments h).2]
    · rw [abs_of_nonneg (increments h).1,abs_of_nonneg (sub_nonneg.mpr h)]
      exact (increments h).2
  · intro x
    have h := le_max_right x (0:ℝ)
    refine ⟨intervalIntegral.integral_nonneg h (fun t ht => (hp _ ht.1).1), ?_⟩
    rw [positivePrimitive,intervalIntegral.integral_of_le h]
    exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => (hp t ht.le).1)) (Ioc_subset_Ioi_self.eventuallySubset)

theorem primitive_compactness {F : ℕ → ℝ → ℝ} {P : ℝ} {upper : ℕ → ℝ}
    (bounds : ∀ k t, 0 ≤ F k t ∧ F k t ≤ upper k)
    (bounded : ∃ U, ∀ k, upper k ≤ U) (converges : Tendsto upper atTop (𝓝 P))
    (zero : ∀ k, F k 0 = 0) (mono : ∀ k, Monotone (F k)) (lip : ∀ k, LipschitzWith 2 (F k)) :
    ∃ f : ℝ → ℝ, (∀ t, Tendsto (fun k => F k t) (hyperfilter ℕ) (𝓝 (f t))) ∧
      f 0 = 0 ∧ Monotone f ∧ LipschitzWith 2 f ∧ ∀ t, f t ≤ P := by
  obtain ⟨U,hU⟩ := bounded
  have lim (t : ℝ) : ∃ x : ℝ, Tendsto (fun k => F k t) (hyperfilter ℕ) (𝓝 x) := by
    have mem : Icc 0 U ∈ ((hyperfilter ℕ).map (fun k => F k t)) := by
      change ∀ᶠ k : ℕ in (hyperfilter ℕ), F k t ∈ Icc 0 U
      exact Eventually.of_forall fun k => ⟨(bounds k t).1, (bounds k t).2.trans (hU k)⟩
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Icc 0 U)
      ((hyperfilter ℕ).map (fun k => F k t)) (le_principal_iff.mpr mem)
    exact ⟨x,hx⟩
  choose f hf using lim
  refine ⟨f,hf,?_,fun a b h => le_of_tendsto_of_tendsto' (hf a) (hf b) (fun k => mono k h),?_,
    fun t => le_of_tendsto_of_tendsto' (hf t) (converges.mono_left Nat.hyperfilter_le_atTop)
      (fun k => (bounds k t).2)⟩
  · exact tendsto_nhds_unique (hf 0) (by simpa only [zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) (hyperfilter ℕ) (𝓝 0)))
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    exact le_of_tendsto' ((hf a).dist (hf b)) (fun k => (lip k).dist_le_mul a b)

end
end DistinctCycleLengths.V2
