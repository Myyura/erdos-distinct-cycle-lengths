module

public import DistinctCycleLengths.ExhaustionPrune
public import DistinctCycleLengths.ExhaustionSmallCost
public import DistinctCycleLengths.ExhaustionScale

/-! Calling the actual cost-sensitive cutoff and discarding negative-profit
samples on the retained graphs. -/
@[expose] public section
namespace DistinctCycleLengths.Exhaustion.Family
open Mesh Mesh.Cutoff MeasureTheory MetricFamily
open scoped Classical
noncomputable section

theorem cut (F : Family) {c : ℝ} (cn : 0≤c) (parts : WholeBalancedCuts c) (cap : F.cycles≤volume)
    {k : ℕ} (hk : 2≤k) {η : ℝ} (ep : 0<η) :
    ∃ H : Family,H.Blocks ∧ H.Affordable ∧ (∀ i,H.count i≤k^2) ∧ H.cycles≤F.cycles ∧
      H.rank≤F.rank ∧ H.cost≤F.cost ∧ F.profit-(24*c+58)*F.cost^((1:ℝ)/4)/k-η ≤ H.profit := by
  let rule (i) := (balanced_rule_of_partitions cn parts (F.model.graph i)).some
  obtain ⟨H,h,capH,b,count,r,m,j⟩ := cost_sensitive_cutoff F.model F.adm cap rule (by positivity) hk ep
  let P := ofFamily H h
  have eq := of_budgets H h
  have prune := prune_spec P
  refine ⟨P.prune,prune_blocks _ (fun i => b _),prune_affordable _,(fun i => count _),
    prune.1.trans (eq.2.2.le.trans capH),prune.2.1.trans (eq.1.le.trans r),prune.2.2.1.trans (eq.2.1.le.trans m),?_⟩
  apply le_trans _ prune.2.2.2
  change _ ≤ 2*P.rank-P.cost
  rw [eq.1,eq.2.1]
  unfold Family.profit Family.cost Family.rank
  simpa only [show 8*(3*c)+58=24*c+58 by ring] using j

end
end DistinctCycleLengths.Exhaustion.Family
