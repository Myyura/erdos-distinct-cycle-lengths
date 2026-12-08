module
public import DistinctCycleLengths.V2CompletionLaw

/-! Allocation of unused length capacity to the parallel-pair chains and
the remaining theta graphs, including the case of an empty short reservoir. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open MeasureTheory Finset MetricFamily
open scoped ENNReal Classical
noncomputable section

def chainFamily {ι : Type*} (j : ι → ℕ) (laws : ι → Measure (ℝ × ℝ)) : MetricFamily ι where
  edges i := Fintype.card (ChainEdge (j i))
  vertices i := j i + 1
  graph i := chainGraph (j i)
  law i := (laws i).map (chainMetric (j i))

theorem chain_connected (j : ℕ) : Mesh.connectedOn (chainGraph j) univ univ = true := by
  apply (Mesh.Subdivision.cut_iff_vertex ..).mpr
  refine ⟨⟨0, mem_univ _⟩, ?_⟩
  intro c aligned v _ w _
  have next (i : Fin j) : c i.castSucc = c i.succ := by
    have h := aligned (edgeLabels j (some (i,false))) trivial (mem_univ _) (mem_univ _)
    simpa [chainGraph, endpoints] using h
  have all (u : Fin (j+1)) : c 0 = c u := by
    induction u using Fin.induction with
    | zero => rfl
    | succ i h => exact h.trans (next i)
  exact (all v).symm.trans (all w)

theorem total_chainMetric (j : ℕ) (p : ℝ × ℝ) :
    lengthOn univ (chainMetric j p) = p.2 + j*p.1/2 := by
  unfold lengthOn chainMetric
  rw [← (edgeLabels j).sum_comp]
  simpa using total_length j p.1 p.2

set_option backward.isDefEq.respectTransparency false in
theorem chainFamily_admissible {ι} (j : ι → ℕ) (μ : ι → Measure (ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)]
    (positive : ∀ i, ∀ᵐ p ∂μ i, 0 < p.1 ∧ 0 < p.2 - (j i : ℝ) * p.1/2)
    (cost : ∀ i, Integrable (fun p : ℝ × ℝ => p.2 + j i * p.1/2) (μ i)) :
    (chainFamily j μ).Admissible := by
  intro i
  refine ⟨Measure.isFiniteMeasure_map _ _, chain_connected _, ?_, ?_⟩
  · apply (ae_map_iff (measurable_chainMetric _).aemeasurable ?_).mpr
    · filter_upwards [positive i] with p hp e
      unfold chainMetric
      cases (edgeLabels (j i)).symm e with
      | none => exact hp.2
      | some _ => exact div_pos hp.1 (by norm_num)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun _ => measurableSet_lt measurable_const (measurable_pi_apply _))
  · apply (integrable_map_measure (measurable_lengthOn _).aestronglyMeasurable
      (measurable_chainMetric _).aemeasurable).mpr
    change Integrable (fun p => lengthOn univ (chainMetric (j i) p)) (μ i)
    simpa only [total_chainMetric] using cost i

theorem chainFamily_profit {ι} [Fintype ι] (j : ι → ℕ) (μ : ι → Measure (ℝ × ℝ)) :
    2*(chainFamily j μ).integratedRank - (chainFamily j μ).integratedCost =
      ∑ i, (2*(j i+1)*(μ i).real Set.univ - ∫ p, p.2 + j i*p.1/2 ∂μ i) := by
  unfold integratedRank integratedCost chainFamily
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change 2 * (((Fintype.card (ChainEdge (j i))+1-(j i+1):ℕ):ℝ) *
      ((μ i).map (chainMetric (j i))).real Set.univ) -
    (∫ w, lengthOn univ w ∂(μ i).map (chainMetric (j i))) = _
  have rank : Fintype.card (ChainEdge (j i))+1-(j i+1) = j i+1 := by
    simpa only [Fintype.card_fin] using chain_rank (j i)
  rw [rank, measureReal_def, Measure.map_apply (measurable_chainMetric _) MeasurableSet.univ,
    Set.preimage_univ, integral_map (measurable_chainMetric _).aemeasurable
      (measurable_lengthOn _).aestronglyMeasurable]
  simp only [Nat.cast_add, Nat.cast_one, total_chainMetric, measureReal_def]
  ring

def longIntensity (j : ℕ) : ℝ≥0∞ := ((2:ℝ≥0∞)^j)⁻¹

def longLaw (j : ℕ) (P ν : Measure ℝ) : Measure (ℝ × ℝ) := longIntensity j • P.prod ν

def demand {ι : Type*} [Fintype ι] (j : ι → ℕ) (ν : ι → Measure ℝ) : ℝ≥0∞ :=
  ∑ i, (j i : ℝ≥0∞)*longIntensity (j i)*ν i Set.univ

theorem long_capacity {ι} [Fintype ι] (j : ι → ℕ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] :
    (chainFamily j (fun i => longLaw (j i) P (ν i))).cycleMeasure =
      demand j ν • P + ∑ i, ν i := by
  change (∑ i, ∑ c ∈ Mesh.cycles (chainGraph (j i)),
    ((longLaw (j i) P (ν i)).map (chainMetric (j i))).map (lengthOn c)) = _
  simp_rw [chain_cycle_measure]
  unfold demand
  rw [sum_smul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hu : P Set.univ = 1 := measure_univ
  rw [longLaw, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
    hu, one_smul]
  simp only [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, longIntensity, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_smul]

/-- Theta graphs have three cycles of the same length. Their mass is one
third of the capacity they are assigned. -/
def thetaLaw (ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (3:ℝ≥0∞)⁻¹ • ν.map (fun x => (x,x))

theorem theta_capacity (ν : Measure ℝ) :
    (chainFamily (fun _ : Unit => 1) (fun _ => thetaLaw ν)).cycleMeasure = ν := by
  unfold cycleMeasure
  rw [Fintype.sum_unique]
  change (∑ c ∈ Mesh.cycles (chainGraph 1), ((thetaLaw ν).map (chainMetric 1)).map (lengthOn c)) = _
  rw [chain_cycle_measure]
  have hm : Measurable (fun x : ℝ => (x,x)) := measurable_id.prodMk measurable_id
  rw [thetaLaw, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
  change 1 • ((3:ℝ≥0∞)⁻¹ • ν.map id) + (2^1 : ℕ) • ((3:ℝ≥0∞)⁻¹ • ν.map id) = ν
  rw [Measure.map_id, ← add_smul]
  change (3:ℕ) • ((3:ℝ≥0∞)⁻¹ • ν) = ν
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  norm_num
  rw [ENNReal.mul_inv_cancel (by norm_num) (by finiteness), one_smul]

def reservoirLaw (K : Measure ℝ) : Measure ℝ :=
  if K Set.univ = 0 then Measure.dirac (4/3 + 1/200) else (K Set.univ)⁻¹ • K

instance reservoir_probability (K : Measure ℝ) [IsFiniteMeasure K] :
    IsProbabilityMeasure (reservoirLaw K) := by
  constructor
  unfold reservoirLaw
  split_ifs with hz
  · simp
  · simp [Measure.smul_apply, ENNReal.inv_mul_cancel hz (measure_ne_top K _)]

theorem reservoir_mass (K : Measure ℝ) [IsFiniteMeasure K] :
    K Set.univ • reservoirLaw K = K := by
  unfold reservoirLaw
  split_ifs with hz
  · have eqn : K = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [eqn]
  · rw [smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top K _), one_smul]

/-- What remains of the short reservoir goes to theta graphs. Together
with the chain rows they recover the reservoir and every long marginal. -/
theorem allocated_capacity {ι} [Fintype ι] (j : ι → ℕ) (K : Measure ℝ) [IsFiniteMeasure K]
    (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)] (enough : demand j ν ≤ K Set.univ) :
    (chainFamily j (fun i => longLaw (j i) (reservoirLaw K) (ν i))).cycleMeasure +
      (chainFamily (fun _ : Unit => 1)
        (fun _ => thetaLaw ((K Set.univ - demand j ν : ℝ≥0∞) • (reservoirLaw K)))).cycleMeasure =
        (K : Measure ℝ) + ∑ i, ν i := by
  rw [long_capacity, theta_capacity, add_right_comm, ← add_smul, add_tsub_cancel_of_le enough]
  rw [reservoir_mass]

end
end DistinctCycleLengths.V2Completion
