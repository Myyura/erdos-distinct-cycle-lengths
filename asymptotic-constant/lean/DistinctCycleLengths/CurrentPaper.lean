module

public import DistinctCycleLengths.V2Order
public import DistinctCycleLengths.V2OptimalPrice
public import DistinctCycleLengths.V2PrescribedSubgraph

/-! The statements of the revised main paper, using intervals for the packing
capacity and the stated big-O bounds at prescribed order and rank. -/
@[expose] public section
namespace DistinctCycleLengths.CurrentPaper
open Filter Set MeasureTheory Finset MetricFamily Mesh.Poisson Asymptotics
open scoped Topology Classical ENNReal
noncomputable section

/-- It suffices to test intervals contained in the positive length axis,
including intervals of the form (0,b]. -/
def IntervalCapacity (μ : Measure ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → μ (Ioc a b) ≤ ENNReal.ofReal (b-a)

private theorem le_volume_of_intervals {μ : Measure ℝ}
    (h : ∀ a b : ℝ, μ (Ioc a b) ≤ ENNReal.ofReal (b-a)) : μ ≤ volume := by
  rw [Real.volume_eq_stieltjes_id, ← Measure.toOuterMeasure_le, StieltjesFunction.measure]
  apply (OuterMeasure.le_ofFunction (m_empty := StieltjesFunction.id.length_empty)).mpr
  intro s
  rw [StieltjesFunction.length_eq]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => ?_
  apply (measure_mono (μ := μ) (t := Ioc a b) ?_).trans (h a b)
  intro x hx
  exact hs ⟨hx,notMem_botSet_of_lt (show x-1 < x by linarith)⟩

/-- Positivity of the actual edge laws forbids any cycle mass at or below
zero, so intervals on the positive axis determine the entire capacity test. -/
theorem cycle_capacity_iff {ι : Type} [Countable ι] (F : MetricFamily ι)
    (adm : F.Admissible) :
    IntervalCapacity (Measure.sum (typeCycles F)) ↔ Measure.sum (typeCycles F) ≤ volume := by
  let μ := Measure.sum (typeCycles F)
  have pos : ∀ᵐ t ∂μ, 0 < t := by
    apply Measure.ae_sum_iff.mpr
    intro i
    apply ae_finsetSum_measure_iff.mpr
    intro C hC
    apply (ae_map_iff (measurable_lengthOn C).aemeasurable measurableSet_Ioi).mpr
    filter_upwards [(adm i).2.2.1] with x hx
    exact sum_pos (fun e _ => hx e) ((Mesh.Subdivision.mem_cycles_iff _ _).mp hC).1.1
  constructor
  · intro caps
    apply le_volume_of_intervals
    intro a b
    have eq : μ (Ioc a b) = μ (Ioc (max a 0) b) := by
      apply measure_congr
      filter_upwards [pos] with t ht
      simp [Set.mem_Ioc,ht]
    exact eq.le.trans ((caps _ _ (le_max_right _ _)).trans
      (ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_max_left a 0) b)))
  · intro cap a b _
    simpa only [Real.volume_Ioc] using cap (Ioc a b)

/-- The paper defines the admissible profits using interval tests. Each
component law is the joint law on the edge lengths of a labelled graph type. -/
def intervalPackingProfits : Set ℝ :=
  {v | ∃ (ι : Type) (_ : Countable ι) (F : MetricFamily ι) (R M : ℝ), F.Admissible ∧
    Summable (fun i => (F.law i).real univ) ∧ IntervalCapacity (Measure.sum (typeCycles F)) ∧
    HasSum (typeRank F) R ∧ HasSum (typeCost F) M ∧ v = 2*R-M}

theorem intervalPackingProfits_eq : intervalPackingProfits = V2.packingProfits := by
  ext v
  constructor
  · rintro ⟨ι,inst,F,R,M,adm,mass,cap,hr,hc,hv⟩
    exact ⟨R,M,⟨ι,inst,F,adm,mass,(cycle_capacity_iff F adm).mp cap,hr,hc⟩,hv⟩
  · rintro ⟨R,M,⟨ι,inst,F,adm,mass,cap,hr,hc⟩,hv⟩
    exact ⟨ι,inst,F,R,M,adm,mass,(cycle_capacity_iff F adm).mpr cap,hr,hc,hv⟩

theorem theorem_1_1 : Tendsto surplus atTop (𝓝 sharpCoefficient) ∧
    IsLUB seedRatios sharpCoefficient := V2.theorem_1_1

theorem theorem_1_2 :
    (∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀,
      (n : ℝ) + sharpCoefficient * Real.sqrt n - K * Real.sqrt n / Paper.logScale n ≤
        extremalEdges n ∧ (extremalEdges n : ℝ) < n + sharpCoefficient * Real.sqrt n) ∧
    ∀ n : ℕ, 1 ≤ n →
      let P := sharpCoefficient^2
      (extremalEdges n : ℝ) ≤ n - 3 + P/2 + Real.sqrt (P*n+P^2/4) ∧
        n - 3 + P/2 + Real.sqrt (P*n+P^2/4) < n + sharpCoefficient*Real.sqrt n := by
  obtain ⟨⟨strict,rate⟩,explicit⟩ := V2.theorem_1_2
  obtain ⟨n₀,large,lower⟩ := rate 1 zero_lt_one
  refine ⟨⟨1,zero_lt_one,n₀,large,?_⟩,explicit⟩
  intro n hn
  have lo := lower n hn
  have hi := strict n (by omega)
  dsimp [Paper.deficit] at lo hi
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

theorem theorem_1_3 :
    IsLUB intervalPackingProfits (sharpCoefficient^2) ∧
    IsLeast {a : ℝ | ∃ p, V2.IsCyclePrice p ∧ a = ∫ t in Ioi 0, p t} (sharpCoefficient^2) ∧
    (∃ p : ℝ → ℝ, V2.IsCyclePrice p ∧ (∀ t, 0 ≤ p t ∧ p t ≤ 2) ∧
      (∫ t in Ioi 0, p t) = sharpCoefficient^2) ∧ Paper.effectiveApproximation := by
  obtain ⟨⟨packing,_⟩,dual,⟨p,hp,bound,area⟩,mesh⟩ := V2.theorem_1_3
  exact ⟨intervalPackingProfits_eq ▸ packing,dual,
    ⟨p,hp,fun t => ⟨hp.nonnegative t,bound t⟩,area⟩,mesh⟩

theorem corollary_8_1 :
    (∀ r : ℕ, 0 < r → 0 ≤ minimumError r) ∧
    (minimumError =O[atTop] (fun r : ℕ => (r:ℝ)^2/Paper.logScale r)) ∧
    (((fun n : ℕ => (extremalEdges n : ℝ)-n-sharpCoefficient*Real.sqrt n) =O[atTop] (fun _ => (1:ℝ))) ↔
      (minimumError =O[atTop] (fun r : ℕ => (r:ℝ)))) :=
  ⟨corollary_6_2.1,corollary_6_2.2.1.isBigO,corollary_6_2.2.2⟩

end
end DistinctCycleLengths.CurrentPaper
