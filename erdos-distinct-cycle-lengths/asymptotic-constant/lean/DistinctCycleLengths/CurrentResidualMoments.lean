module
public import DistinctCycleLengths.CurrentResidualMeasure

/-! The common integer denominator used by the row checker represents
the actual integrated credit, demand and a lower bound for supply. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentResidual
open V2Completion Set MeasureTheory
open scoped ENNReal
noncomputable section

private theorem scale_pos : 0 < scale := by decide
theorem denominator_pos : 0 < denominator := by decide

private theorem ordered (r : Row) (v : r.Valid) : lower r < upper r :=
  (div_lt_div_iff_of_pos_right (by exact_mod_cast scale_pos)).mpr (by exact_mod_cast v.1)

private theorem width_eq (r : Row) (v : r.Valid) :
    (r.width:ℚ) = (r.hi:ℚ)-r.lo := Nat.cast_sub v.1.le

private theorem pow_eq (r : Row) (v : r.Valid) :
    (2:ℚ)^r.bin * 2^(47-r.bin) = 2^47 := by rw [← pow_add,Nat.add_sub_of_le v.2.2.1]

theorem mass_scaled (r : Row) (v : r.Valid) :
    (piece r).mass * (3*(scale:ℚ)^2) = (r.width:ℚ)*r.controlSum := by
  rw [piece,bernstein_mass _ _ _ _ _ _ (ordered r v),width_eq r v]
  unfold lower upper Row.controlSum
  push_cast
  have nz : (scale:ℚ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  field_simp [nz]

theorem first_scaled (r : Row) (v : r.Valid) :
    (piece r).firstMoment * (12*(scale:ℚ)^3) =
      (r.width:ℚ)*(4*r.lo*(r.controlSum:ℚ)+r.width*(r.left+2*(r.middle:ℚ)+3*r.right)) := by
  rw [piece,bernstein_firstMoment _ _ _ _ _ _ (ordered r v),width_eq r v]
  unfold lower upper Row.controlSum
  push_cast
  have nz : (scale:ℚ) ≠ 0 := by exact_mod_cast scale_pos.ne'
  field_simp [nz]

theorem credit_scaled (r : Row) (v : r.Valid) :
    (piece r).credit = (r.totals.credit:ℚ)/denominator := by
  have hm := mass_scaled r v
  have hf := first_scaled r v
  unfold QuadPiece.credit
  change ((2+2*(r.bin:ℚ)/3)*(piece r).mass - (piece r).firstMoment)/2^r.bin = _
  unfold Row.totals denominator
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity [scale_pos])]
  rw [show (10133099161583616:ℚ) = 72*2^47 by norm_num,← pow_eq r v]
  linear_combination
    (8*(6+2*(r.bin:ℚ))*2^r.bin*2^(47-r.bin)*scale)*hm -
    (6*2^r.bin*2^(47-r.bin))*hf

private theorem scaled_mass (r : Row) (v : r.Valid) :
    (piece r).mass = (r.width*r.controlSum:ℕ)/(3*(scale:ℚ)^2) := by
  apply (eq_div_iff (by positivity [scale_pos])).2
  simpa using mass_scaled r v

theorem demand_exact (r : Row) (v : r.Valid) :
    (∫⁻ t in Ici 2, demandDensity t ∂weight r) =
      ENNReal.ofReal ((r.totals.demand:ℝ)/denominator) := by
  by_cases short : r.bin < 2
  · have bound : (upper r:ℝ) ≤ 2 := by
      have up : upper r ≤ 2 := by
        unfold upper
        apply (div_le_iff₀ (by exact_mod_cast scale_pos)).2
        have end' := v.2.2.2.2
        have idx : r.bin+2 ≤ 3 := by omega
        have aux : 2*(r.bin+2)*scale ≤ 6*scale := Nat.mul_le_mul_right _ (by omega)
        exact_mod_cast (show r.hi ≤ 2*scale by omega)
      exact_mod_cast up
    have zero : (weight r).restrict (Ici 2) = 0 :=
      Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr
        ((support r).mono fun t ht => not_le.mpr (ht.2.trans_le bound)))
    rw [zero,lintegral_zero_measure]
    simp [Row.totals,short]
  · have long : 2 ≤ r.bin := by omega
    have bot : 2 ≤ lower r := by
      rcases v.2.2.2.1 with hz|hb
      · omega
      unfold lower
      apply (le_div_iff₀ (by exact_mod_cast scale_pos)).2
      have aux : 6*scale ≤ 2*(r.bin+1)*scale := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast (show 2*scale ≤ r.lo by omega)
    have whole : (weight r).restrict (Ici 2) = weight r :=
      Measure.restrict_eq_self_of_ae_mem ((support r).mono (fun _ ht => le_trans (by exact_mod_cast bot) ht.1.le))
    rw [whole,lintegral_congr_ae ((support r).mono
      (fun t ht => show demandDensity t = r.bin*longIntensity r.bin by rw [demandDensity,station_on_span r v ht])),
      lintegral_const,mass_univ r v]
    have eq : (r.bin:ℚ)/2^r.bin*(piece r).mass = (r.totals.demand:ℚ)/denominator := by
      rw [scaled_mass r v]
      simp only [Row.totals,ite_eq_right short,denominator]
      push_cast
      rw [show (10133099161583616:ℚ) = 72*2^47 by norm_num,← pow_eq r v]
      field_simp
      ring
    have cast := congrArg (fun q : ℚ => ENNReal.ofReal (q:ℝ)) eq
    push_cast at cast
    rw [← cast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (by positivity)]
    simp [longIntensity,div_eq_mul_inv]

theorem supply_bound (r : Row) (v : r.Valid) :
    ENNReal.ofReal ((r.totals.supply:ℝ)/denominator) ≤ weight r reservoir := by
  by_cases inside : 4*scale ≤ 3*r.lo ∧ 300*r.hi ≤ 403*scale
  · have sub : span r ⊆ reservoir := by
      intro t ht
      have l : (4/3:ℚ) ≤ lower r := (div_le_div_iff₀ (by norm_num) (by exact_mod_cast scale_pos)).2
        (by rw [mul_comm (r.lo:ℚ) 3]; exact_mod_cast inside.1)
      have h : upper r ≤ (403/300:ℚ) := (div_le_div_iff₀ (by exact_mod_cast scale_pos) (by norm_num)).2
        (by rw [mul_comm (r.hi:ℚ) 300]; exact_mod_cast inside.2)
      have lo : (4/3:ℝ) ≤ lower r := by simpa using (Rat.cast_le (K:=ℝ)).2 l
      have hi : (upper r:ℝ) ≤ 403/300 := by simpa using (Rat.cast_le (K:=ℝ)).2 h
      exact ⟨lo.trans_lt ht.1,by have := ht.2.trans_le hi; linarith⟩
    have whole : weight r reservoir = weight r univ := by
      rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem ((support r).mono fun _ ht => sub ht)]
    rw [whole,mass_univ r v]
    apply ENNReal.ofReal_le_ofReal
    rw [scaled_mass r v]
    simp only [Row.totals,ite_eq_left inside,denominator]
    push_cast
    have hs : (scale:ℝ) ≠ 0 := by exact_mod_cast scale_pos.ne'
    field_simp [hs]
    ring_nf
    exact le_rfl
  · simp [Row.totals,inside]

end
end DistinctCycleLengths.CurrentResidual
