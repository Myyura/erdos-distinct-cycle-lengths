module

public import DistinctCycleLengths.CutoffBalancedBridge
public import DistinctCycleLengths.MeshCountableRounding
public import DistinctCycleLengths.MetricFamilyOperations
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Lemma 4.7 for a measure over arbitrary graph types. Finite input cost
and unit cycle capacity imply summable ranks; a finite subfamily retains
all but a prescribed amount of profit. -/
@[expose] public section
namespace DistinctCycleLengths.Mesh.Cutoff
open Finset MeasureTheory MetricFamily Poisson Filter
open scoped BigOperators Classical Topology
noncomputable section
variable {I : Type*} (F : MetricFamily I)
theorem finitePart_cycle_le (s : Finset I) : (finitePart F s).cycleMeasure ≤ Measure.sum (typeCycles F) := by
  intro A
  change (∑ i : ↥s,typeCycles F i) A ≤ _
  rw [Measure.finsetSum_apply,sum_coe_sort s (fun i => typeCycles F i A)]
  exact (ENNReal.sum_le_tsum _).trans (Measure.le_sum_apply _ _)

theorem rank_summable (adm : F.Admissible) (cap : Measure.sum (typeCycles F) ≤ volume)
    {u : ℝ} (cost : HasSum (typeCost F) u) : Summable (typeRank F) := by
  have nn (i) : 0 ≤ typeRank F i := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have cm (i) : 0 ≤ typeCost F i := integral_nonneg_of_ae ((adm i).2.2.1.mono fun w hw => sum_nonneg (fun e _ => (hw e).le))
  apply summable_of_sum_le nn (c:=sharpCoefficient^2*u+1)
  intro s
  let H := finitePart F s
  have bound := capacity_rank_bound H (fun p => adm p.val) ((finitePart_cycle_le F s).trans cap)
  have fee : H.integratedCost ≤ u := by
    change (∑ p : ↥s,typeCost F p.val) ≤ u
    rw [sum_coe_sort]
    exact sum_le_hasSum s (fun i _ => cm i) cost
  have hard := bound.trans (mul_le_mul_of_nonneg_left fee (sq_nonneg sharpCoefficient))
  change (∑ p : ↥s,typeRank F p.val)^2 ≤ _ at hard
  rw [sum_coe_sort] at hard
  nlinarith only [hard,sq_nonneg ((∑ i ∈ s,typeRank F i)-1),sq_nonneg (∑ i ∈ s,typeRank F i)]

theorem cost_cutoff_of_partitions (adm : F.Admissible) (cap : Measure.sum (typeCycles F) ≤ volume)
    {u c η : ℝ} (cost : HasSum (typeCost F) u) (cn : 0≤c) (cuts : WholeBalancedCuts c)
    {k : ℕ} (hk : 2≤k) (ep : 0<η) :
    ∃ h : ℕ, ∃ H : MetricFamily (Fin h), H.Admissible ∧ H.cycleMeasure ≤ Measure.sum (typeCycles F) ∧
      (∀ p,isCyclicBlock (H.graph p)=true) ∧ (∀ p,(cycles (H.graph p)).card ≤ k^2) ∧
      H.integratedRank ≤ ∑' i,typeRank F i ∧ H.integratedCost ≤ u ∧
      2*(∑' i,typeRank F i) - u - (24*c+58)*u^((1:ℝ)/4)/k-η ≤ 2*H.integratedRank-H.integratedCost := by
  have rs := rank_summable F adm cap cost
  have rn (i) : 0 ≤ typeRank F i := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have cm (i) : 0 ≤ typeCost F i := integral_nonneg_of_ae ((adm i).2.2.1.mono fun w hw => sum_nonneg (fun e _ => (hw e).le))
  let r := ∑' i,typeRank F i
  have d := (rs.hasSum.const_mul 2).sub cost
  have nz : 0 < η/2 := half_pos ep
  obtain ⟨s,close⟩ := (d.eventually_const_lt (sub_lt_self (2*r-u) nz)).exists
  let S := finitePart F s
  have admS : S.Admissible := fun p => adm p.val
  let plan (i : ↥s) := (balanced_rule_of_partitions cn cuts (S.graph i)).some
  obtain ⟨B,admB,caps,block,count,rank,costB,net⟩ := cost_sensitive_cutoff S admS ((finitePart_cycle_le F s).trans cap)
    plan (show 0 ≤ 3*c by positivity) hk nz
  have sr : S.integratedRank ≤ r := by
    change (∑ p : ↥s,typeRank F p.val) ≤ r; rw [sum_coe_sort]; exact sum_le_hasSum _ (fun i _ => rn i) rs.hasSum
  have sc : S.integratedCost ≤ u := by
    change (∑ p : ↥s,typeCost F p.val) ≤ u; rw [sum_coe_sort]; exact sum_le_hasSum _ (fun i _ => cm i) cost
  have small : 0 ≤ S.integratedCost := sum_nonneg fun i _ => cm i.val
  have q := Real.rpow_le_rpow small sc (by norm_num : (0:ℝ) ≤ 1/4)
  let e := (Fintype.equivFin ((p:↥s) × Small (S.graph p) k)).symm
  refine ⟨_,B.reindex e,(fun p => admB (e p)),(B.reindex_cycles e).trans_le (caps.trans (finitePart_cycle_le F s)),
    (fun p => block (e p)),(fun p => count (e p)),?_,?_,?_⟩
  · rw [reindex_rank]; exact rank.trans sr
  · rw [reindex_cost]; exact costB.trans sc
  · rw [reindex_rank,reindex_cost]
    have tar : 2*r-u-η/2 < 2*S.integratedRank-S.integratedCost := by
      change _ < 2*(∑ p : ↥s,typeRank F p.val)-(∑ p : ↥s,typeCost F p.val)
      simpa only [sum_coe_sort,sum_sub_distrib,←mul_sum] using close
    have pay := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 24*c+58)) (Nat.cast_nonneg k : 0≤(k:ℝ))
    change 2*r-u-_ -η ≤ _
    rw [show 8*(3*c)+58=24*c+58 by ring] at net
    linarith only [tar,pay,net]

end
end DistinctCycleLengths.Mesh.Cutoff
