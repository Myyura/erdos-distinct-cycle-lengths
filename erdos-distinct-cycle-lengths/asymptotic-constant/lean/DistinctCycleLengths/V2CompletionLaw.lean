module
public import DistinctCycleLengths.V2CompletionChain
public import DistinctCycleLengths.MetricFamilies
public import DistinctCycleLengths.MeshSubdivisionRows
import Mathlib.Algebra.Order.Floor.Ring

/-! The cycle measure of a chain with an arbitrary joint law of its short
and long lengths. Both multiplicities are derived on the labelled graph. -/
@[expose] public section
namespace DistinctCycleLengths.V2Completion
open Mesh Mesh.Subdivision MetricFamily MeasureTheory Finset
open scoped Classical ENNReal

noncomputable section

def edgeLabels (j : ℕ) := Fintype.equivFin (ChainEdge j)
def chainGraph (j : ℕ) := labelled (edgeLabels j) (Equiv.refl (Fin (j+1))) endpoints

def chainMetric (j : ℕ) (p : ℝ × ℝ) (e : Fin (Fintype.card (ChainEdge j))) :=
  edgeLength p.1 p.2 ((edgeLabels j).symm e)

theorem measurable_chainMetric (j : ℕ) : Measurable (chainMetric j) := by
  apply Measurable.of_eval
  intro e
  unfold chainMetric
  cases (edgeLabels j).symm e with
  | none => exact measurable_snd.sub ((measurable_const.mul measurable_fst).div_const _)
  | some _ => exact measurable_fst.div_const _

def labelledChainCycles (j : ℕ) : (Fin j ⊕ (Fin j → Bool)) ≃ ↥(cycles (chainGraph j)) :=
  (chainCycles j).trans <| (edgeLabels j).finsetCongr.subtypeEquiv (fun s => by
    change Cycle endpoints s ↔ (s.map _) ∈ cycles _
    rw [cycles, mem_filter]
    simpa only [chainGraph, mem_univ, true_and] using
      (labelled_cycle (edgeLabels j) (Equiv.refl (Fin (j+1))) endpoints s).symm)

theorem cycle_length_pair {j} (i : Fin j) (p : ℝ × ℝ) :
    lengthOn (labelledChainCycles j (Sum.inl i)).val (chainMetric j p) = p.1 := by
  change (∑ e ∈ (pair i).map (edgeLabels j).toEmbedding, chainMetric j p e) = _
  simpa [chainMetric] using (pair_length i p.1 p.2)

theorem cycle_length_route {j} (b : Fin j → Bool) (p : ℝ × ℝ) :
    lengthOn (labelledChainCycles j (Sum.inr b)).val (chainMetric j p) = p.2 := by
  change (∑ e ∈ (route b).map (edgeLabels j).toEmbedding, chainMetric j p e) = _
  simpa [chainMetric] using (route_length b p.1 p.2)

/-- The mass pushed forward along every simple cycle has exactly the two
marginals, with the multiplicities used in the completion integral. -/
theorem chain_cycle_measure (j : ℕ) (μ : Measure (ℝ × ℝ)) :
    (∑ c ∈ cycles (chainGraph j), (μ.map (chainMetric j)).map (lengthOn c)) =
      j • μ.map Prod.fst + (2^j : ℕ) • μ.map Prod.snd := by
  let f (c : ↥(cycles (chainGraph j))) := (μ.map (chainMetric j)).map (lengthOn c.val)
  have hp (i : Fin j) : f (labelledChainCycles j (Sum.inl i)) = μ.map Prod.fst := by
    unfold f
    rw [Measure.map_map (measurable_lengthOn _) (measurable_chainMetric _)]
    exact congrArg (fun g => μ.map g) (funext (cycle_length_pair i))
  have hr (b : Fin j → Bool) : f (labelledChainCycles j (Sum.inr b)) = μ.map Prod.snd := by
    unfold f
    rw [Measure.map_map (measurable_lengthOn _) (measurable_chainMetric _)]
    exact congrArg (fun g => μ.map g) (funext (cycle_length_route b))
  change _ = _
  rw [← sum_coe_sort (cycles (chainGraph j)) (fun c => (μ.map (chainMetric j)).map (lengthOn c))]
  change ∑ c, f c = _
  rw [← (labelledChainCycles j).sum_comp f, Fintype.sum_sum_type]
  simp [hp, hr]

def stationCount (t : ℝ) : ℕ := ⌊3*t/2⌋₊ - 1

theorem allowed_station_count {t : ℝ} (ht : 2 ≤ t) (hT : t ≤ 102401579/3200000) :
    2 ≤ stationCount t ∧ stationCount t ≤ 47 ∧ (2:ℝ)/3*(stationCount t + 1) ≤ t := by
  have lo : 3 ≤ ⌊3*t/2⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hi : ⌊3*t/2⌋₊ < 49 := (Nat.floor_lt' (by decide)).mpr (by linarith)
  have eqn : stationCount t + 1 = ⌊3*t/2⌋₊ := by unfold stationCount; omega
  have real_eq := congrArg (fun k : ℕ => (k:ℝ)) eqn
  push_cast at real_eq
  have h := Nat.floor_le (by linarith : 0 ≤ 3*t/2)
  refine ⟨by unfold stationCount; omega, by unfold stationCount; omega, ?_⟩
  linarith

theorem chainMetric_positive {x t : ℝ} (hx : x ∈ Set.Ioo (4/3) (4/3+1/100))
    (ht : 2 ≤ t) (hT : t ≤ 102401579/3200000) :
    ∀ e, 0 < chainMetric (stationCount t) (x,t) e := by
  intro e
  obtain ⟨_,hi,lb⟩ := allowed_station_count ht hT
  have jr : (stationCount t : ℝ) ≤ 47 := by exact_mod_cast hi
  have hmul := mul_le_mul_of_nonneg_left hx.2.le (Nat.cast_nonneg (α := ℝ) (stationCount t))
  unfold chainMetric
  cases (edgeLabels (stationCount t)).symm e with
  | none => change 0 < t - stationCount t*x/2; linarith
  | some _ => change 0 < x/2; linarith [hx.1]

end
end DistinctCycleLengths.V2Completion
