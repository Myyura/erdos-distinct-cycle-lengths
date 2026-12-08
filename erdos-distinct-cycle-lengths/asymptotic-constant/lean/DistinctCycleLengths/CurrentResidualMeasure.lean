module
public import DistinctCycleLengths.CurrentQuadrature
public import DistinctCycleLengths.CurrentResidualArithmetic

/-! On each rational interval the available density is a nonnegative
quadratic in the Bernstein basis. Its mass, first moment and completion
credit have exact closed forms. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentResidual
open V2Completion Set MeasureTheory
open scoped ENNReal
noncomputable section

def lower (r : Row) : ℚ := r.lo / (scale:ℚ)
def upper (r : Row) : ℚ := r.hi / (scale:ℚ)

def bernstein (l h x y z : ℚ) (j : ℕ) : QuadPiece :=
  ⟨l,h,(x*h^2-2*y*l*h+z*l^2)/(h-l)^2,
    (-2*x*h+2*y*(h+l)-2*z*l)/(h-l)^2,(x-2*y+z)/(h-l)^2,j⟩

def piece (r : Row) : QuadPiece := bernstein (lower r) (upper r)
  (r.left/(scale:ℚ)) (r.middle/(scale:ℚ)) (r.right/(scale:ℚ)) r.bin

private theorem scale_pos : 0 < scale := by decide
private theorem ordered (r : Row) (v : r.Valid) : lower r < upper r :=
  (div_lt_div_iff_of_pos_right (by exact_mod_cast scale_pos)).mpr (by exact_mod_cast v.1)

theorem fits (r : Row) (v : r.Valid) : (piece r).Fits := by
  refine ⟨(ordered r v).le,?_,?_⟩
  · rcases v.2.2.2.1 with h|h
    · exact Or.inl h
    · right
      change 2*((r.bin:ℚ)+1)/3 ≤ r.lo/(scale:ℚ)
      rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast scale_pos)]
      rw [mul_comm (r.lo:ℚ) 3]
      exact_mod_cast h
  · change (r.hi:ℚ)/scale ≤ 2*((↑(r.bin+1):ℚ)+1)/3
    rw [div_le_div_iff₀ (by exact_mod_cast scale_pos) (by norm_num)]
    push_cast
    have hh : 3*(r.hi:ℚ) ≤ 2*(r.bin+2)*scale := by exact_mod_cast v.2.2.2.2
    linarith

theorem bernstein_mass (l h x y z : ℚ) (j : ℕ) (inc : l < h) :
    (bernstein l h x y z j).mass = (h-l)*(x+y+z)/3 := by
  unfold bernstein QuadPiece.mass QuadPiece.moment
  dsimp
  field_simp [sub_ne_zero.mpr inc.ne']
  ring

theorem bernstein_firstMoment (l h x y z : ℚ) (j : ℕ) (inc : l < h) :
    (bernstein l h x y z j).firstMoment =
      (h-l)*(4*l*(x+y+z)+(h-l)*(x+2*y+3*z))/12 := by
  unfold bernstein QuadPiece.firstMoment QuadPiece.moment
  dsimp
  field_simp [sub_ne_zero.mpr inc.ne']
  ring

def span (r : Row) : Set ℝ := Ioo (lower r : ℝ) (upper r : ℝ)
def weight (r : Row) : Measure ℝ :=
  (volume.restrict (span r)).withDensity (fun t => ENNReal.ofReal ((piece r).density t))

private theorem continuous_density (r : Row) : Continuous (piece r).density := by
  unfold QuadPiece.density; fun_prop

theorem bernstein_density (r : Row) (t : ℝ) :
    (piece r).density t =
      (((r.left:ℝ)/scale)*((upper r:ℝ)-t)^2 +
        2*((r.middle:ℝ)/scale)*((upper r:ℝ)-t)*(t-(lower r:ℝ)) +
        ((r.right:ℝ)/scale)*(t-(lower r:ℝ))^2)/((upper r:ℝ)-(lower r:ℝ))^2 := by
  simp only [piece,bernstein,QuadPiece.density]
  push_cast
  ring

theorem density_nonneg (r : Row) {t : ℝ} (ht : t ∈ span r) :
    0 ≤ (piece r).density t := by
  rw [bernstein_density]
  have ll := sub_nonneg.mpr ht.1.le
  have hh := sub_nonneg.mpr ht.2.le
  positivity

theorem support (r : Row) : ∀ᵐ t ∂weight r, t ∈ span r := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioo

theorem integral_eq (r : Row) (v : r.Valid) (f : ℝ → ℝ) :
    (∫ t, f t ∂weight r) = ∫ t in (lower r:ℝ)..(upper r:ℝ), f t*(piece r).density t := by
  rw [weight,integral_withDensity_eq_integral_toReal_smul (continuous_density r).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by exact_mod_cast (ordered r v).le),integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (span r) from measurableSet_Ioo)] with t ht
  rw [ENNReal.toReal_ofReal (density_nonneg r ht),smul_eq_mul,mul_comm]

theorem credit_integral (r : Row) (v : r.Valid) :
    (∫ t, completionValue t ∂weight r) = ((piece r).credit:ℝ) :=
  (integral_eq r v _).trans ((piece r).credit_exact (fits r v))

theorem mass_univ (r : Row) (v : r.Valid) :
    weight r univ = ENNReal.ofReal ((piece r).mass:ℝ) := by
  have inc : (lower r:ℝ) ≤ upper r := by exact_mod_cast (ordered r v).le
  have itg : Integrable (piece r).density (volume.restrict (span r)) :=
    (continuous_density r).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have pos : 0 ≤ᵐ[volume.restrict (span r)] (piece r).density :=
    (ae_restrict_mem (μ:=volume) (show MeasurableSet (span r) from measurableSet_Ioo)).mono
      fun _ ht => density_nonneg r ht
  rw [weight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal itg pos]
  congr 1
  rw [span,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le inc]
  exact (piece r).mass_exact

theorem mass_nonneg (r : Row) (v : r.Valid) : 0 ≤ (piece r).mass := by
  rw [piece,bernstein_mass _ _ _ _ _ _ (ordered r v)]
  have := (ordered r v).le
  positivity

theorem finite_weight (r : Row) (v : r.Valid) : IsFiniteMeasure (weight r) :=
  ⟨(mass_univ r v).symm ▸ ENNReal.ofReal_lt_top⟩

theorem support_window (r : Row) (v : r.Valid) : ∀ᵐ t ∂weight r, 0<t ∧ t ≤ maxLength := by
  filter_upwards [support r] with t ht
  have l0 : 0 ≤ lower r := by unfold lower; positivity
  have hT : upper r ≤ (102401579/3200000:ℚ) := by
    unfold upper
    rw [div_le_div_iff₀ (by exact_mod_cast scale_pos) (by norm_num)]
    exact_mod_cast v.2.1
  exact ⟨lt_of_le_of_lt (by exact_mod_cast l0) ht.1,
    ht.2.le.trans (by simpa [maxLength] using (Rat.cast_le (K:=ℝ)).2 hT)⟩

theorem station_on_span (r : Row) (v : r.Valid) {t : ℝ} (ht : t ∈ span r) :
    stationCount t = r.bin := by
  have high : (upper r:ℝ) ≤ knot (r.bin+1) := by
    simpa [QuadPiece.lowerKnot,knot,piece,bernstein] using
      (Rat.cast_le (K:=ℝ)).2 (fits r v).2.2
  have top : ⌊3*t/2⌋₊ < r.bin+2 := (Nat.floor_lt' (by omega)).mpr (by
    have up := ht.2.trans_le high; unfold knot at up; push_cast at up ⊢; linarith)
  rcases v.2.2.2.1 with z|lo
  · unfold stationCount; omega
  · have b : knot r.bin ≤ (lower r:ℝ) := by
      have q : QuadPiece.lowerKnot r.bin ≤ lower r := by
        unfold QuadPiece.lowerKnot lower
        rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast scale_pos),mul_comm (r.lo:ℚ) 3]
        exact_mod_cast lo
      simpa [QuadPiece.lowerKnot,knot] using (Rat.cast_le (K:=ℝ)).2 q
    have bot : r.bin+1 ≤ ⌊3*t/2⌋₊ := Nat.le_floor (by
      have := b.trans ht.1.le; unfold knot at this; push_cast; linarith)
    unfold stationCount; omega

end
end DistinctCycleLengths.CurrentResidual
