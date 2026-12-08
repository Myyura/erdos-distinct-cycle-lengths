module
public import DistinctCycleLengths.V2ResidualCompletion
public import DistinctCycleLengths.V2K14PhysicalPacking
public import DistinctCycleLengths.V2K14Ledger
import Mathlib.MeasureTheory.Function.Floor

/-! The residual measure in Proposition 7.1 determines the single cycles,
theta reservoir, and long-chain bins. Its demand and profit are integrals
of the functions in the paper. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Set Finset MeasureTheory MetricFamily
open scoped Classical ENNReal NNReal
noncomputable section

def reservoir : Set ℝ := Set.Ioo (4/3) (4/3+1/100)
def maxLength : ℝ := 102401579/3200000
def demandDensity (t : ℝ) : ℝ≥0∞ := stationCount t * longIntensity (stationCount t)

private theorem count_measurable : Measurable stationCount := by
  unfold stationCount
  exact (Nat.measurable_floor.comp (show Measurable (fun t : ℝ => 3*t/2) by fun_prop)).sub_const 1

private def longBin (i : Fin 48) := Ici (2:ℝ) ∩ {t | stationCount t = i.val}

private theorem bin_measurable (i : Fin 48) : MeasurableSet (longBin i) :=
  measurableSet_Ici.inter (count_measurable (measurableSet_singleton i.val))

private theorem long_partition (μ : Measure ℝ) (hi : ∀ᵐ t ∂μ, t ≤ maxLength) :
    μ.restrict (Ici 2) = ∑ i : Fin 48, μ.restrict (longBin i) := by
  have eq : Ici (2:ℝ) =ᵐ[μ] ⋃ i : Fin 48, longBin i := by
    filter_upwards [hi] with t ht
    apply propext
    constructor
    · intro h
      have bound := (allowed_station_count h ht).2.1
      exact mem_iUnion.mpr ⟨⟨stationCount t,by omega⟩,h,rfl⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hi.1
  rw [Measure.restrict_congr_set eq,Measure.restrict_iUnion _ bin_measurable,Measure.sum_fintype]
  intro i j ne
  apply Set.disjoint_left.mpr
  intro t left right
  exact ne (Fin.ext (left.2.symm.trans right.2))

private theorem long_demand (μ : Measure ℝ) (hi : ∀ᵐ t ∂μ, t ≤ maxLength) :
    demand Fin.val (fun i : Fin 48 => μ.restrict (longBin i)) =
      ∫⁻ t in Ici 2, demandDensity t ∂μ := by
  rw [long_partition μ hi,lintegral_finsetSum_measure]
  unfold demand
  apply sum_congr rfl
  intro i _
  rw [← lintegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) (bin_measurable i)] with t ht
  rw [demandDensity,show stationCount t=i.val from ht.2]

private theorem short_partition (μ : Measure ℝ) :
    μ.restrict (Iic (4/3)) + μ.restrict (Ioo (4/3) 2 \ reservoir) +
      μ.restrict reservoir + μ.restrict (Ici 2) = μ := by
  have res : MeasurableSet reservoir := measurableSet_Ioo
  have rsub : reservoir ⊆ Ioo (4/3) 2 := fun t ht => ⟨ht.1,by linarith [ht.2]⟩
  have sep : Disjoint (Set.Ioo (4/3) 2 \ reservoir) reservoir := Set.disjoint_sdiff_left
  have join : (Set.Ioo (4/3) 2 \ reservoir) ∪ reservoir = Set.Ioo (4/3) 2 :=
    sdiff_union_of_subset rsub
  have sep' : Disjoint (Iic (4/3:ℝ)) (Ioo (4/3) 2) :=
    Set.disjoint_left.mpr fun _ lt h => (not_lt_of_ge lt) h.1
  have join' : Set.Iic (4/3:ℝ) ∪ Set.Ioo (4/3) 2 = Set.Iio 2 := by
    ext t
    simp only [Set.mem_union,Set.mem_Iic,Set.mem_Ioo,Set.mem_Iio]
    constructor
    · rintro (h|h) <;> linarith [show (4/3:ℝ)<2 by norm_num]
    · intro h
      rcases le_or_gt t (4/3) with h'|h'
      exacts [Or.inl h',Or.inr ⟨h',h⟩]
  rw [add_assoc (μ.restrict (Iic _)) _ _,← Measure.restrict_union sep res,join,
    ← Measure.restrict_union sep' measurableSet_Ioo,join',← compl_Iio]
  exact Measure.restrict_add_restrict_compl measurableSet_Iio

private theorem integrable_value (μ : Measure ℝ) [IsFiniteMeasure μ]
    (supp : ∀ᵐ t ∂μ, 0 < t ∧ t ≤ maxLength) : Integrable completionValue μ := by
  have meas : Measurable completionValue := by
    unfold completionValue binValue
    have cast : Measurable (fun t : ℝ => (stationCount t : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp count_measurable
    have den : Measurable (fun t : ℝ => (2:ℝ)^stationCount t) :=
      (measurable_of_countable (fun n : ℕ => (2:ℝ)^n)).comp count_measurable
    exact ((measurable_const.add ((measurable_const.mul cast).div_const 3)).sub measurable_id).div den
  apply (integrable_const (100:ℝ)).mono' meas.aestronglyMeasurable
  filter_upwards [supp] with t ht
  have nt : stationCount t ≤ 47 := by
    have low : ⌊3*t/2⌋₊ < 49 := (Nat.floor_lt' (by decide)).mpr (by
      unfold maxLength at ht; linarith [ht.2])
    unfold stationCount; omega
  have nr : ((stationCount t : ℕ):ℝ) ≤ 47 := by exact_mod_cast nt
  have nonneg := Nat.cast_nonneg (α := ℝ) (stationCount t)
  have den : (1:ℝ) ≤ 2^stationCount t := one_le_pow₀ (by norm_num)
  rw [Real.norm_eq_abs,completionValue,binValue,abs_div,abs_of_pos (zero_lt_one.trans_le den)]
  apply (div_le_iff₀ (zero_lt_one.trans_le den)).mpr
  apply (le_trans _ (mul_le_mul_of_nonneg_left den (by norm_num : (0:ℝ) ≤ 100)))
  rw [abs_le]
  unfold maxLength at ht
  constructor <;> linarith [ht.1,ht.2]

/-- The completion lemma for a single residual measure. The short-cycle
demand uses its actual long part and the available mass of the stated
reservoir. Capacity is tested against the cycle measure of the base family. -/
theorem complete_residual {I : Type} [Fintype I] (F : MetricFamily I) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (adm : F.Admissible) (cap : F.cycleMeasure + μ ≤ volume)
    (support : ∀ᵐ t ∂μ, 0 < t ∧ t ≤ maxLength)
    (supply : (∫⁻ t in Ici 2, demandDensity t ∂μ) ≤ μ reservoir) :
    familyProfit F + (∫ t, completionValue t ∂μ) ≤ sharpCoefficient^2 := by
  let S := μ.restrict (Iic (4/3))
  let Q := μ.restrict (Ioo (4/3) 2 \ reservoir)
  let K := μ.restrict reservoir
  let ν (i : Fin 48) := μ.restrict (longBin i)
  have hi := support.mono fun _ h => h.2
  have parts : S+Q+K+∑ i,ν i = μ := by
    rw [← long_partition μ hi]
    exact short_partition μ
  have hS : ∀ᵐ t ∂S, 0<t ∧ t ≤ 4/3 := by
    filter_upwards [ae_restrict_of_ae support,ae_restrict_mem (μ:=μ) measurableSet_Iic] with t h ht
    exact ⟨h.1,ht⟩
  have hQ : ∀ᵐ t ∂Q, 4/3≤t ∧ t≤2 := by
    filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Ioo.diff (show MeasurableSet reservoir from measurableSet_Ioo))] with t h
    exact ⟨h.1.1.le,h.1.2.le⟩
  have hK : ∀ᵐ t ∂K, t ∈ reservoir := ae_restrict_mem measurableSet_Ioo
  have hν (i : Fin 48) : ∀ᵐ t ∂ν i, 2≤t ∧ t≤maxLength ∧ stationCount t=i.val := by
    filter_upwards [ae_restrict_of_ae hi,ae_restrict_mem (μ:=μ) (bin_measurable i)] with t ht hr
    exact ⟨hr.1,ht,hr.2⟩
  have enough : demand Fin.val ν ≤ K univ := by
    rw [long_demand μ hi]
    simpa only [K,Measure.restrict_apply_univ] using supply
  have result := residual_profit_le F Fin.val S Q K ν adm (parts ▸ cap) enough hS hQ hK hν
  have h := integrable_value μ support
  have int (A : Set ℝ) := h.mono_measure (Measure.restrict_le_self (s:=A))
  have sum_int : Integrable completionValue (∑ i,ν i) :=
    integrable_finsetSum_measure.mpr (fun i _ => int (longBin i))
  conv_lhs => enter [2]; rw [← parts]
  rw [integral_add_measure (((int _).add_measure (int _)).add_measure (int _)) sum_int,
    integral_add_measure ((int _).add_measure (int _)) (int _),
    integral_add_measure (int _) (int _),integral_finsetSum_measure (fun i _ => int (longBin i))]
  linarith only [result]

def capacityWindow : Measure ℝ := volume.restrict (Set.Ioo 0 maxLength)
def residualOf (h : ℝ → ℝ≥0∞) : Measure ℝ := capacityWindow.withDensity (fun t => 1-h t)

/-- Supply, demand and credit in terms of the same pointwise density used
by the scalar integration in the certificate. -/
theorem residual_integrals (h : ℝ → ℝ≥0∞) (hm : Measurable h) :
    (residualOf h) reservoir = ∫⁻ t in reservoir, (1-h t) ∂capacityWindow ∧
    (∫⁻ t in Ici 2, demandDensity t ∂residualOf h) =
      (∫⁻ t in Ici 2, (1-h t)*demandDensity t ∂capacityWindow) ∧
    (∫ t, completionValue t ∂residualOf h) =
      ∫ t in Set.Ioo 0 maxLength, (1-h t).toReal*completionValue t := by
  have hr : Measurable (fun t => 1-h t) := measurable_const.sub hm
  have finite (t : ℝ) : 1-h t < ∞ := tsub_le_self.trans_lt ENNReal.one_lt_top
  refine ⟨withDensity_apply _ measurableSet_Ioo,?_,?_⟩
  · unfold residualOf
    rw [restrict_withDensity measurableSet_Ici]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hr
      (Filter.Eventually.of_forall finite) demandDensity
  · exact integral_withDensity_eq_integral_toReal_smul hr
      (Filter.Eventually.of_forall finite) completionValue

private theorem residual_le_window (h : ℝ → ℝ≥0∞) : residualOf h ≤ capacityWindow := by
  calc
    residualOf h ≤ capacityWindow.withDensity 1 := withDensity_mono
      (Filter.Eventually.of_forall (fun _ => tsub_le_self))
    _ = _ := withDensity_one

/-- A density envelope on the length window frees exactly the complementary
measure there. The finite mass and endpoint conditions follow from the window. -/
theorem complete_from_density {I : Type} [Fintype I] (F : MetricFamily I)
    (adm : F.Admissible) (h : ℝ → ℝ≥0∞) (hm : Measurable h)
    (hu : ∀ᵐ t ∂capacityWindow, h t ≤ 1)
    (cover : F.cycleMeasure ≤ capacityWindow.withDensity h)
    (supply : (∫⁻ t in Ici 2, demandDensity t ∂residualOf h) ≤ (residualOf h) reservoir) :
    familyProfit F + (∫ t, completionValue t ∂residualOf h) ≤ sharpCoefficient^2 := by
  let : IsFiniteMeasure capacityWindow :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  let _ := isFiniteMeasure_of_le capacityWindow (residual_le_window h)
  have sum : capacityWindow.withDensity h + residualOf h = capacityWindow := by
    rw [residualOf,← withDensity_add_left hm]
    apply (withDensity_congr_ae _).trans withDensity_one
    filter_upwards [hu] with t ht
    exact add_tsub_cancel_of_le ht
  have support : ∀ᵐ t ∂capacityWindow, t∈Set.Ioo 0 maxLength := ae_restrict_mem measurableSet_Ioo
  apply complete_residual F (residualOf h) adm _ _ supply
  · exact ((add_le_add_left cover _).trans_eq sum).trans Measure.restrict_le_self
  · have hs : ∀ᵐ t ∂residualOf h, t ∈ Set.Ioo 0 maxLength := ae_mono (residual_le_window h) support
    exact hs.mono fun _ ht => ⟨ht.1,ht.2.le⟩

/-- The residual integral required beyond the verified profit of the
4,119 actual graph laws. It is an input to the directed density sweep. -/
def requiredCredit : ℚ :=
  7595758121567371614465387812346614498074468008793483979432599 /
    3686400000000000000000000000000000000000000000000000000000000

theorem physical_profit_add_credit :
    familyProfit V2K14.physical + (requiredCredit:ℝ) = V2K14.Ledger.target := by
  unfold familyProfit
  rw [V2K14.physical_profit]
  norm_num [requiredCredit,V2K14.Ledger.target]

/-- Proposition 7.1 given the actual cycle-density envelope and its three
directed integral bounds. Its stated coefficient is deduced in Lean from
the graph packing and the exact rational target. -/
theorem proposition_7_1_of_sweep (h : ℝ → ℝ≥0∞) (hm : Measurable h)
    (hu : ∀ᵐ t ∂capacityWindow, h t ≤ 1)
    (cover : V2K14.physical.cycleMeasure ≤ capacityWindow.withDensity h)
    (head : (1/100 : ℝ≥0∞) ≤ (residualOf h) reservoir)
    (load : (∫⁻ t in Ici 2, demandDensity t ∂residualOf h) ≤
      (5659098128144784867 / 50000000000000000000000 : ℝ≥0∞))
    (credit : (requiredCredit:ℝ) ≤ ∫ t, completionValue t ∂residualOf h) :
    (V2K14.Ledger.target:ℝ) ≤ sharpCoefficient^2 ∧
      1.575237708669818346654938 < sharpCoefficient := by
  have enough := load.trans ((show (5659098128144784867 / 50000000000000000000000 : ℝ≥0∞)
    ≤ 1/100 by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_div,ENNReal.toReal_div]
      norm_num).trans head)
  have gain := complete_from_density _ V2K14.physical_admissible h hm hu cover enough
  have bound : (V2K14.Ledger.target:ℝ) ≤ sharpCoefficient^2 := by
    rw [← physical_profit_add_credit]
    exact (add_le_add_right credit _).trans gain
  exact ⟨bound,V2K14.Ledger.coefficient_lt_from_profit bound⟩

end
end DistinctCycleLengths.V2Completion
