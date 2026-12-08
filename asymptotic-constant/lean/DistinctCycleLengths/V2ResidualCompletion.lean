module
public import DistinctCycleLengths.V2CompletedPacking

/-! Completion of all three length ranges in Section 7. Short cycles, the
undisplaced theta rows, and the shared reservoir contribute their full
marginal measures. The same profit function applies on every range. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Finset MetricFamily MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

/-- A single cycle of length `t`, drawn with length law `ν`. -/
def circles (ν : Measure ℝ) : MetricFamily Unit :=
  chainFamily (fun _ => 0) (fun _ => ν.map (fun t => (t,t)))

private theorem diagonal : Measurable (fun t : ℝ => (t,t)) :=
  measurable_id.prodMk measurable_id

theorem circles_capacity (ν : Measure ℝ) : (circles ν).cycleMeasure = ν := by
  unfold cycleMeasure
  rw [Fintype.sum_unique]
  change (∑ c ∈ Mesh.cycles (chainGraph 0),
    (((ν.map (fun t => (t,t))).map (chainMetric 0)).map (lengthOn c))) = _
  rw [chain_cycle_measure, Measure.map_map measurable_snd diagonal]
  change 0 • _ + (2^0 : ℕ) • ν.map id = ν
  simp

theorem circles_admissible (ν : Measure ℝ) [IsFiniteMeasure ν]
    (pos : ∀ᵐ t ∂ν, 0 < t) (hi : Integrable id ν) : (circles ν).Admissible := by
  change Integrable (fun x : ℝ => x) ν at hi
  apply chainFamily_admissible
  · intro i
    apply (ae_map_iff diagonal.aemeasurable ?_).mpr
    · simpa using pos
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const (show Measurable (fun p : ℝ × ℝ => p.2-(0:ℕ)*p.1/2) by fun_prop))
  · intro i
    apply (integrable_map_measure (by fun_prop) diagonal.aemeasurable).mpr
    simpa [Function.comp_def,id_def] using hi

theorem circles_profit (ν : Measure ℝ) [IsFiniteMeasure ν] (hi : Integrable id ν) :
    familyProfit (circles ν) = ∫ t, 2-t ∂ν := by
  change Integrable (fun x : ℝ => x) ν at hi
  unfold familyProfit circles
  rw [chainFamily_profit, Fintype.sum_unique, measureReal_def,
    Measure.map_apply diagonal MeasurableSet.univ, integral_map diagonal.aemeasurable (by fun_prop),
    integral_sub (integrable_const _) hi, integral_const]
  simp [measureReal_def,smul_eq_mul,mul_comm]

private theorem bounded_moment {ν : Measure ℝ} [IsFiniteMeasure ν] (A : ℝ)
    (bounds : ∀ᵐ t ∂ν, 0 ≤ t ∧ t ≤ A) : Integrable id ν := by
  refine (integrable_const A).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [bounds] with t h
  simpa [Real.norm_of_nonneg h.1] using h.2

private theorem reservoir_short (K : Measure ℝ)
    (hs : ∀ᵐ x ∂K, x ∈ Set.Ioo (4/3) (4/3+1/100)) :
    ∀ᵐ x ∂reservoirLaw K, x ∈ Set.Ioo (4/3) (4/3+1/100) := by
  unfold reservoirLaw
  split_ifs
  · simp
    norm_num
  · exact Measure.ae_smul_measure hs _

private theorem theta_integrated (ν : Measure ℝ) [IsFiniteMeasure ν] (hi : Integrable id ν) :
    familyProfit (theta ν) = ∫ x, 4/3-x/2 ∂ν := by
  change Integrable (fun x : ℝ => x) ν at hi
  rw [theta_profit, integral_sub (integrable_const _) (hi.div_const 2), integral_const, integral_div]
  simp [smul_eq_mul,mul_comm]

private theorem gain_join {I J : Type} [Fintype I] [Fintype J]
    (F : MetricFamily I) (G : MetricFamily J) :
    familyProfit (F.join G) = familyProfit F + familyProfit G := by
  obtain ⟨r,c,_⟩ := join_budgets F G
  unfold familyProfit
  rw [r,c]
  ring

/-- The complete residual can be split into circles, free theta rows,
the theta reservoir, and long bins. The only demand test is on the reservoir. -/
theorem residual_profit_le {I J : Type} [Fintype I] [Fintype J]
    (F : MetricFamily I) (j : J → ℕ) (S Q K : Measure ℝ)
    [IsFiniteMeasure S] [IsFiniteMeasure Q] [IsFiniteMeasure K]
    (ν : J → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (adm : F.Admissible)
    (cap : F.cycleMeasure + (S + Q + K + ∑ i, ν i) ≤ volume)
    (enough : demand j ν ≤ K univ)
    (small : ∀ᵐ t ∂S, 0 < t ∧ t ≤ 4/3)
    (medium : ∀ᵐ t ∂Q, 4/3 ≤ t ∧ t ≤ 2)
    (reserve : ∀ᵐ t ∂K, t ∈ Set.Ioo (4/3) (4/3+1/100))
    (long : ∀ i, ∀ᵐ t ∂ν i, 2 ≤ t ∧ t ≤ 102401579/3200000 ∧ stationCount t = j i) :
    familyProfit F + (∫ t, completionValue t ∂S) + (∫ t, completionValue t ∂Q) +
        (∫ t, completionValue t ∂K) + ∑ i, ∫ t, completionValue t ∂ν i ≤ sharpCoefficient^2 := by
  have hS := bounded_moment (4/3) (small.mono fun _ h => ⟨h.1.le,h.2⟩)
  have hQ := bounded_moment 2 (medium.mono fun _ h => ⟨by linarith [h.1],h.2⟩)
  have hK := bounded_moment 2 (reserve.mono fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩)
  have short := reservoir_short K reserve
  have hP := bounded_moment 2 (short.mono fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩)
  have hν i := bounded_moment (102401579/3200000) ((long i).mono fun _ h => ⟨by linarith [h.1],h.2.1⟩)
  let base := (F.join (circles S)).join (theta Q)
  have baseadm : base.Admissible := by
    rintro ((i|i)|i)
    · exact adm i
    · exact circles_admissible S (small.mono fun _ h => h.1) hS i
    · exact theta_admissible Q hQ (medium.mono fun _ h => by linarith [h.1]) i
  have basecap : base.cycleMeasure + (K + ∑ i, ν i) ≤ volume := by
    rw [show base.cycleMeasure = _ from (join_budgets _ _).2.2,
      (join_budgets F (circles S)).2.2,circles_capacity,show (theta Q).cycleMeasure=Q from theta_capacity Q]
    simpa [add_assoc] using cap
  have bound := completed_profit_le base j K ν baseadm basecap enough hP hν short long
  dsimp only [base] at bound
  rw [gain_join,gain_join,circles_profit S hS,theta_integrated Q hQ,theta_integrated K hK] at bound
  have small_eq : (∫ t, completionValue t ∂S) = ∫ t, 2-t ∂S := by
    apply integral_congr_ae
    filter_upwards [small] with t h
    rw [(values_on_bin (j:=0) (Or.inl rfl) (by norm_num [knot]; exact h.2)).1]
    simp [binValue]
  have mid_eq (μ : Measure ℝ) (hh : ∀ᵐ t ∂μ, 4/3 ≤ t ∧ t ≤ 2) :
      (∫ t, completionValue t ∂μ) = ∫ t, 4/3-t/2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hh] with t h
    rw [(values_on_bin (j:=1) (Or.inr (by norm_num [knot] at *; linarith [h.1]))
      (by norm_num [knot] at *; linarith [h.2])).1]
    norm_num [binValue]
    ring
  have tail_eq i : (∫ t, completionValue t ∂ν i) =
      ∫ t, (longIntensity (j i)).toReal * (2+2*(j i:ℝ)/3-t) ∂ν i := by
    apply integral_congr_ae
    filter_upwards [long i] with t h
    simp only [completionValue,h.2.2,binValue,longIntensity,ENNReal.toReal_inv,ENNReal.toReal_pow,
      ENNReal.toReal_ofNat,div_eq_inv_mul]
  rw [small_eq,mid_eq Q medium,mid_eq K (reserve.mono fun _ h => ⟨h.1.le,by linarith [h.2]⟩)]
  simpa only [tail_eq] using bound

end
end DistinctCycleLengths.V2Completion
