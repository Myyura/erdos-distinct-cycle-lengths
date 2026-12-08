module
public import DistinctCycleLengths.V2K14ShortLedger

/-! A short certificate for the lower endpoint printed to four decimal
places. Only single cycles and theta graphs are needed after the base rows. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.Short
open MeasureTheory Set Finset V2Completion
open scoped Classical ENNReal
noncomputable section

def component (j : Fin 4) := capacityWindow.withDensity (stepDensity j)
def fillMeasure : Measure ℝ := ∑ j : Fin 4, component j

private theorem measure_of_component (j : Fin 4) :
    component j = ENNReal.ofReal (mass j) • volume.restrict (Set.Ioo 0 (edge j)) := by
  have ends := stop_bounds j
  rw [component,show stepDensity j = (Set.Iio (edge j)).indicator (fun _ => ENNReal.ofReal (mass j)) from rfl,
    withDensity_indicator measurableSet_Iio,withDensity_const,capacityWindow,
    Measure.restrict_restrict measurableSet_Iio]
  congr 2
  ext t
  simp only [mem_inter_iff,Set.mem_Iio,Set.mem_Ioo]
  constructor
  · exact fun h => ⟨h.2.1,h.1⟩
  · intro h
    refine ⟨h.2,h.1,?_⟩
    unfold maxLength
    linarith [ends.2,h.2]

private theorem measure_of_density : fillMeasure = capacityWindow.withDensity density := by
  have h := withDensity_tsum (μ := capacityWindow) step_measurable
  rw [tsum_fintype,Measure.sum_fintype] at h
  have d : (∑ j : Fin 4, stepDensity j) = density := by
    funext t
    simp [density,Finset.sum_apply]
  exact (d ▸ h).symm

private theorem support_component (j : Fin 4) : ∀ᵐ t ∂component j, 0<t ∧ t<2 := by
  rw [measure_of_component]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=0) (b:=edge j))] with t ht
  exact ⟨ht.1,ht.2.trans (stop_bounds j).2⟩

private theorem finite_component (j : Fin 4) : IsFiniteMeasure (component j) := by
  rw [measure_of_component]
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo 0 (edge j))) := isFiniteMeasure_restrict.mpr (by simp)
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem integrable_component (j : Fin 4) : Integrable completionValue (component j) := by
  let _ := finite_component j
  apply integrable_value _ _
  exact (support_component j).mono fun _ h => ⟨h.1,by unfold maxLength; linarith [h.2]⟩

theorem exact_short_credit :
    (∫ t, completionValue t ∂fillMeasure) = 26373160001183947497/12800000000000000000 := by
  have coeff (j : Fin 4) : (∫ t, completionValue t ∂component j) =
      mass j * binPrimitive 1 (edge j) := by
    rw [measure_of_component,integral_smul_measure,ENNReal.toReal_ofReal (nonneg_mass _),
      smul_eq_mul,← integral_Ioc_eq_integral_Ioo]
    have ends := stop_bounds j
    rw [← intervalIntegral.integral_of_le (show 0 ≤ edge j by linarith [ends.1]),
      completion_integral 0 _ (by linarith [ends.1])]
    have first := (values_on_bin (j:=0) (t:=0) (Or.inl rfl) (by norm_num [knot])).2
    have last := (values_on_bin (j:=1) (t:=edge j)
      (Or.inr (by norm_num [knot]; exact ends.1)) (by norm_num [knot]; exact ends.2.le)).2
    rw [first,last,binPrimitive_zero]
    ring
  unfold fillMeasure
  rw [integral_finsetSum_measure (fun j _ => integrable_component j)]
  simp_rw [coeff]
  norm_num [Fin.sum_univ_succ,edge,cellWidth,stop,weight,mass,binPrimitive,knot]

/-- The profit of the base rows and four uniform prefixes, with no
long-chain demand. -/
theorem rounded_profit_bound
    (cover : V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity ledgerEnvelope) :
    familyProfit V2K14.physical + 26373160001183947497/12800000000000000000 ≤ sharpCoefficient^2 := by
  have budgeted : V2K14.physical.cycleMeasure + fillMeasure ≤ volume := by
    rw [measure_of_density]
    calc
      _ ≤ capacityWindow.withDensity ledgerEnvelope + capacityWindow.withDensity density :=
        add_le_add_left cover _
      _ = capacityWindow.withDensity (ledgerEnvelope + density) :=
        (withDensity_add_left ledgerEnvelope_measurable _).symm
      _ ≤ capacityWindow.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall budget)
      _ ≤ volume := withDensity_one.le.trans Measure.restrict_le_self
  let _ (j : Fin 4) := finite_component j
  let _ : IsFiniteMeasure fillMeasure := by unfold fillMeasure; infer_instance
  have hs : ∀ᵐ t ∂fillMeasure, 0<t ∧ t<2 := ae_finsetSum_measure_iff.mpr (fun j _ => support_component j)
  have noTail : fillMeasure.restrict (Set.Ici 2) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr (hs.mono fun _ h => not_le.mpr h.2))
  have paid := complete_residual V2K14.physical fillMeasure V2K14.physical_admissible budgeted
    (hs.mono fun _ h => ⟨h.1,by unfold maxLength; linarith [h.2]⟩) (by rw [noTail]; simp)
  simpa only [exact_short_credit] using paid

/-- Once the actual 4,119 graph laws lie below the coarse ledger envelope,
the four-decimal endpoint follows without an integral or long-chain
certificate. The hypothesis mentions only the physical cycle measure. -/
theorem coefficient_gt_15752
    (cover : V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity ledgerEnvelope) :
    (1.5752:ℝ) < sharpCoefficient := by
  have paid := rounded_profit_bound cover
  rw [familyProfit,V2K14.physical_profit] at paid
  have nonneg := coefficient_bounds.1
  norm_num at paid
  nlinarith only [paid,nonneg]

end
end DistinctCycleLengths.V2K14.Ledger.Short
