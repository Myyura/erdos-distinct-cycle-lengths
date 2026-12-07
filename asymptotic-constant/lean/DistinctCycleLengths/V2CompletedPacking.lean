module
public import DistinctCycleLengths.V2CompletionPrimitive
public import DistinctCycleLengths.V2Packing
public import DistinctCycleLengths.MetricFamilyOperations

/-! A single feasible packing after the long chains and the remainder of
the theta reservoir are joined to an existing family. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Finset MetricFamily MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

private theorem long_finite (j : ℕ) (P ν : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure ν] :
    IsFiniteMeasure (longLaw j P ν) := (P.prod ν).smul_finite (by unfold longIntensity; finiteness)

theorem long_admissible {ι} (j : ι → ℕ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (hP : Integrable id P) (hν : ∀ i, Integrable id (ν i))
    (short : ∀ᵐ x ∂P, x ∈ Set.Ioo (4/3) (4/3+1/100))
    (long : ∀ i, ∀ᵐ t ∂ν i, 2 ≤ t ∧ t ≤ 102401579/3200000 ∧ stationCount t = j i) :
    (chainFamily j (fun i => longLaw (j i) P (ν i))).Admissible := by
  let (i : ι) : IsFiniteMeasure (longLaw (j i) P (ν i)) := long_finite ..
  apply chainFamily_admissible
  · intro i
    apply Measure.ae_smul_measure
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae short,
      Measure.quasiMeasurePreserving_snd.ae (long i)] with p hp ht
    obtain ⟨tlo,thi,eq⟩ := ht
    obtain ⟨_,hi,klo⟩ := allowed_station_count tlo thi
    rw [eq] at hi klo
    have jr : (j i:ℝ) ≤ 47 := by exact_mod_cast hi
    have product := mul_le_mul_of_nonneg_left hp.2.le (Nat.cast_nonneg (α := ℝ) (j i))
    refine ⟨by linarith [hp.1],by linarith⟩
  · intro i
    have prod := ((hν i).comp_snd P).add (((hP.comp_fst (ν i)).const_mul (j i:ℝ)).div_const 2)
    exact prod.smul_measure (by unfold longIntensity; finiteness)

theorem theta_admissible (K : Measure ℝ) [IsFiniteMeasure K]
    (integrable : Integrable id K) (positive : ∀ᵐ x ∂K, 0 < x) : (theta K).Admissible := by
  have diag : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  let _ : IsFiniteMeasure (thetaLaw K) := (K.map (fun x => (x,x))).smul_finite (by norm_num)
  apply chainFamily_admissible
  · intro i
    apply Measure.ae_smul_measure
    apply (ae_map_iff diag.aemeasurable ?_).mpr
    · filter_upwards [positive] with x hx
      exact ⟨hx,by push_cast; linarith⟩
    · change MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2-(1:ℕ)*p.1/2}
      exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const (show Measurable (fun p : ℝ×ℝ => p.2-(1:ℕ)*p.1/2) by fun_prop))
  · intro i
    apply Integrable.smul_measure _ (by norm_num)
    apply (integrable_map_measure (show AEStronglyMeasurable (fun p : ℝ×ℝ => p.2+(1:ℕ)*p.1/2) _ by fun_prop) diag.aemeasurable).mpr
    change Integrable (fun x : ℝ => x + (1:ℕ)*x/2) K
    apply (integrable.const_mul (3/2:ℝ)).congr
    filter_upwards with x
    change (3/2)*x = x+(1:ℕ)*x/2
    push_cast; ring

theorem completed_profit_le {I J : Type} [Fintype I] [Fintype J]
    (F : MetricFamily I) (j : J → ℕ) (K : Measure ℝ) [IsFiniteMeasure K]
    (ν : J → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (adm : F.Admissible) (cap : F.cycleMeasure + (K + ∑ i, ν i) ≤ volume)
    (enough : demand j ν ≤ K univ) (hP : Integrable id (reservoirLaw K))
    (hν : ∀ i, Integrable id (ν i))
    (short : ∀ᵐ x ∂reservoirLaw K, x ∈ Set.Ioo (4/3) (4/3+1/100))
    (long : ∀ i, ∀ᵐ t ∂ν i, 2 ≤ t ∧ t ≤ 102401579/3200000 ∧ stationCount t = j i) :
    familyProfit F + familyProfit (theta K) +
        ∑ i, ∫ t, (longIntensity (j i)).toReal * (2+2*(j i:ℝ)/3-t) ∂ν i ≤ sharpCoefficient^2 := by
  let L := chainFamily j (fun i => longLaw (j i) (reservoirLaw K) (ν i))
  let tail := K univ - demand j ν
  have hf : tail ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top K univ) tsub_le_self
  let θ := theta (tail • reservoirLaw K)
  let _ : IsFiniteMeasure (tail • reservoirLaw K) := (reservoirLaw K).smul_finite hf
  have hL : L.Admissible := long_admissible j _ ν hP hν short long
  have hθ : θ.Admissible := theta_admissible _ (hP.smul_measure hf) (Measure.ae_smul_measure
    (short.mono (fun x hx => by linarith [hx.1])) tail)
  have all : (F.join (L.join θ)).Admissible := by
    rintro (i|i|i)
    · exact adm i
    · exact hL i
    · exact hθ i
  obtain ⟨lr,lc,ls⟩ := join_budgets L θ
  obtain ⟨fr,fc,fs⟩ := join_budgets F (L.join θ)
  have hcap : (F.join (L.join θ)).cycleMeasure ≤ volume := by
    rw [fs,ls,show L.cycleMeasure+θ.cycleMeasure=K+∑ i,ν i from allocated_capacity j K ν enough]
    exact cap
  have bound := V2.packing_profit_le (V2.finite_packing_achieves _ all hcap)
  rw [fr,fc,lr,lc] at bound
  have gain : familyProfit L + familyProfit θ = _ := allocated_profit j K ν enough hP hν
  unfold familyProfit at gain ⊢
  linarith only [gain,bound]

end
end DistinctCycleLengths.V2Completion
