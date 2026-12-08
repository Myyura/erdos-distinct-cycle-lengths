module

public import DistinctCycleLengths.CutoffCountable
public import DistinctCycleLengths.MeshLimit

/-! The variational packing formulas for finite measures on countably many
labelled graph types. Each graph type carries its own joint law of positive
edge lengths. All cycle lengths are counted with multiplicity. -/
@[expose] public section
namespace DistinctCycleLengths.V2

open Finset Filter MeasureTheory Set
open DistinctCycleLengths.MetricFamily
open DistinctCycleLengths.Mesh.Poisson
open scoped Topology Classical

/-- The rank and cost attained by a feasible metric packing. Countably many
types suffice since all finite multigraphs admit finite labels. -/
def PackingAchieves (R M : ℝ) : Prop :=
  ∃ (I : Type) (_ : Countable I) (F : MetricFamily I), F.Admissible ∧
    Summable (fun i => (F.law i).real univ) ∧ Measure.sum (typeCycles F) ≤ volume ∧
    HasSum (typeRank F) R ∧ HasSum (typeCost F) M

theorem finite_packing_achieves {I : Type} [Fintype I] (F : MetricFamily I)
    (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume) :
    PackingAchieves F.integratedRank F.integratedCost := by
  refine ⟨I, inferInstance, F, adm, (hasSum_fintype _).summable, ?_,
    hasSum_fintype _, hasSum_fintype _⟩
  simpa only [Measure.sum_fintype, typeCycles, MetricFamily.cycleMeasure] using cap

/-- Bound the square of the rank of a countable packing by exhausting its
graph types by finite sets. This also covers zero total cost. -/
theorem packing_rank_sq_le {R M : ℝ} (h : PackingAchieves R M) :
    R^2 ≤ sharpCoefficient^2*M := by
  obtain ⟨I, _, F, adm, _, cap, hr, hc⟩ := h
  apply le_of_tendsto_of_tendsto' (hr.pow 2) (hc.const_mul (sharpCoefficient^2))
  intro s
  have b := capacity_rank_bound (finitePart F s) (fun i => adm i.val)
    ((Mesh.Cutoff.finitePart_cycle_le F s).trans cap)
  change (∑ i : ↥s, typeRank F i.val)^2 ≤ _ * (∑ i : ↥s, typeCost F i.val) at b
  simpa only [sum_coe_sort] using b

theorem packing_profit_le {R M : ℝ} (h : PackingAchieves R M) :
    2*R-M ≤ sharpCoefficient^2 := by
  have hC : 0 < sharpCoefficient := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans_le
    sqrt_two_le_coefficient
  have bound := packing_rank_sq_le h
  by_contra! bad
  nlinarith only [bound,sq_nonneg (R-sharpCoefficient^2),
    mul_pos (sq_pos_of_pos hC) (sub_pos.mpr bad)]

def packingProfits : Set ℝ := {v | ∃ R M, PackingAchieves R M ∧ v=2*R-M}
def packingRatios : Set ℝ := {v | ∃ R M, PackingAchieves R M ∧ 0<M ∧ v=R^2/M}

/-- One exponential graph law can approximate the upper bound on both
objectives at once. -/
private theorem near_packing {a : ℝ} (ha : a < sharpCoefficient^2) :
    ∃ v, a < v ∧ v ∈ packingProfits ∧ v ∈ packingRatios := by
  have hC : 0 < sharpCoefficient := (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).trans_le
    sqrt_two_le_coefficient
  obtain ⟨F,adm,cap,close,_,cost⟩ := near_optimal_family (max_lt ha (sq_pos_of_pos hC))
  have pos := (le_max_right _ _).trans_lt close
  have pack := finite_packing_achieves F adm cap
  refine ⟨F.integratedRank,(le_max_left _ _).trans_lt close,
    ⟨_,_,pack,by rw [cost]; ring⟩,⟨_,_,pack,cost.symm ▸ pos,?_⟩⟩
  rw [cost,eq_div_iff pos.ne']
  ring

/-- Proposition 4.1. Both the profit and the cost-normalized rank have
least upper bound equal to the square of the discrete graph coefficient. -/
theorem proposition_5_1 :
    IsLUB packingProfits (sharpCoefficient^2) ∧ IsLUB packingRatios (sharpCoefficient^2) := by
  constructor
  · constructor
    · rintro _ ⟨R,M,pack,rfl⟩
      exact packing_profit_le pack
    · intro u hu
      by_contra! hu'
      obtain ⟨v,hv,inP,_⟩ := near_packing hu'
      exact hv.not_ge (hu inP)
  · constructor
    · rintro _ ⟨R,M,pack,pos,rfl⟩
      exact (div_le_iff₀ pos).mpr (packing_rank_sq_le pack)
    · intro u hu
      by_contra! hu'
      obtain ⟨v,hv,_,inQ⟩ := near_packing hu'
      exact hv.not_ge (hu inQ)


/-- A graphwise cycle price on the positive length axis. Its values outside
that axis have no effect on the constraints or the objective. -/
structure IsCyclePrice (p : ℝ → ℝ) : Prop where
  measurable : Measurable p
  nonnegative : ∀ t, 0 ≤ p t
  integrable : IntegrableOn p (Ioi 0)
  covers : ∀ {m n : ℕ} (G : Mesh.Edges m n), Mesh.connectedOn G univ univ = true →
    ∀ x : Fin m → ℝ, (∀ e, 0 < x e) →
      2*((m+1-n : ℕ) : ℝ) - lengthOn univ x ≤ ∑ C ∈ Mesh.cycles G, p (lengthOn C x)

/-- Integrating the graphwise price inequalities against a finite family.
The domination of the cycle measure gives integrability even for unbounded
prices. -/
theorem finite_price_coverage {I : Type} [Fintype I] (F : MetricFamily I)
    (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume) {p : ℝ → ℝ}
    (price : IsCyclePrice p) :
    2*F.integratedRank - F.integratedCost ≤ ∫ t, (Ioi (0:ℝ)).indicator p t ∂F.cycleMeasure := by
  let q := (Ioi (0:ℝ)).indicator p
  have mq : Measurable q := price.measurable.indicator measurableSet_Ioi
  have iq : Integrable q := (integrable_indicator_iff measurableSet_Ioi).mpr price.integrable
  have iF := iq.mono_measure cap
  have ii (i : I) : Integrable q (typeCycles F i) :=
    integrable_finsetSum_measure.mp iF i (mem_univ i)
  have iC (i : I) (C) (hc : C ∈ Mesh.cycles (F.graph i)) :
      Integrable q ((F.law i).map (lengthOn C)) :=
    integrable_finsetSum_measure.mp (ii i) C hc
  have pull (i : I) (C : Finset (Fin (F.edges i))) :
      (∫ t, q t ∂(F.law i).map (lengthOn C)) = ∫ x, q (lengthOn C x) ∂F.law i :=
    integral_map (measurable_lengthOn C).aemeasurable mq.aestronglyMeasurable
  have each (i : I) : 2*typeRank F i - typeCost F i ≤ ∫ t, q t ∂typeCycles F i := by
    let := (adm i).1
    have pullInt (C) (hc : C ∈ Mesh.cycles (F.graph i)) :
        Integrable (fun x => q (lengthOn C x)) (F.law i) :=
      (integrable_map_measure mq.aestronglyMeasurable
        (measurable_lengthOn C).aemeasurable).mp (iC i C hc)
    have h := integral_mono_ae ((integrable_const (2*((F.edges i+1-F.vertices i : ℕ):ℝ))).sub
      (adm i).2.2.2) (integrable_finsetSum _ (fun C hc => pullInt C hc)) (by
        filter_upwards [(adm i).2.2.1] with x hx
        apply (price.covers _ (adm i).2.1 x hx).trans
        apply sum_le_sum
        intro C hc
        have pos : 0 < lengthOn C x :=
          sum_pos (fun e _ => hx e) ((Mesh.Subdivision.mem_cycles_iff _ C).mp hc).1.1
        simp [q, Set.indicator_of_mem (Set.mem_Ioi.mpr pos)])
    simp only [Pi.sub_apply] at h
    rw [integral_finsetSum _ (fun C hc => pullInt C hc),
      integral_sub (integrable_const _) (adm i).2.2.2,integral_const,smul_eq_mul] at h
    rw [typeCycles,integral_finsetSum_measure (fun C hc => iC i C hc)]
    simp_rw [pull]
    simpa [typeRank,typeCost,mul_comm,mul_left_comm,mul_assoc] using h
  change _ ≤ ∫ t, q t ∂∑ i, typeCycles F i
  rw [integral_finsetSum_measure (fun i _ => ii i)]
  simpa only [MetricFamily.integratedRank,MetricFamily.integratedCost,mul_sum,
    ← sum_sub_distrib,typeRank,typeCost,typeCycles] using sum_le_sum (fun i _ => each i)

/-- Weak duality on the part of the length axis used by a finite packing. -/
theorem finite_price_bound_on {I : Type} [Fintype I] (F : MetricFamily I) (adm : F.Admissible)
    {A : Set ℝ} (hA : MeasurableSet A) (sub : A ⊆ Ioi 0) (cap : F.cycleMeasure ≤ volume.restrict A)
    {p : ℝ → ℝ} (price : IsCyclePrice p) :
    2*F.integratedRank - F.integratedCost ≤ ∫ t in A, p t := by
  let q := (Ioi (0:ℝ)).indicator p
  have iq : Integrable q := (integrable_indicator_iff measurableSet_Ioi).mpr price.integrable
  apply (finite_price_coverage F adm (cap.trans Measure.restrict_le_self) price).trans
  apply (integral_mono_measure cap (ae_of_all _ (fun t => Set.indicator_nonneg
    (fun z _ => price.nonnegative z) t)) iq.integrableOn).trans_eq
  exact integral_congr_ae ((ae_restrict_mem hA).mono fun t ht => indicator_of_mem (sub ht) p)

theorem finite_price_bound {I : Type} [Fintype I] (F : MetricFamily I)
    (adm : F.Admissible) (cap : F.cycleMeasure ≤ volume) {p : ℝ → ℝ}
    (price : IsCyclePrice p) :
    2*F.integratedRank - F.integratedCost ≤ ∫ t in Ioi 0, p t := by
  let q := (Ioi (0:ℝ)).indicator p
  have iq : Integrable q := (integrable_indicator_iff measurableSet_Ioi).mpr price.integrable
  apply (finite_price_coverage F adm cap price).trans
  exact (integral_mono_measure cap (ae_of_all _ fun t => Set.indicator_nonneg
    (fun z _ => price.nonnegative z) t) iq).trans_eq (integral_indicator measurableSet_Ioi)

/-- Lemma 4.3 (weak duality) for every Borel cycle price, including
unbounded integrable prices. -/
theorem lemma_5_3 {p : ℝ → ℝ} (price : IsCyclePrice p) :
    sharpCoefficient^2 ≤ ∫ t in Ioi 0, p t := by
  by_contra! bad
  obtain ⟨F,adm,cap,h,_,cost⟩ := near_optimal_family bad
  have bound := finite_price_bound F adm cap price
  rw [cost] at bound
  linarith

end DistinctCycleLengths.V2
