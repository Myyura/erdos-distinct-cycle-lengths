module
public import DistinctCycleLengths.CutoffCountable
public import DistinctCycleLengths.ExhaustionFamily

/-! Approximating a Borel family by finitely many graph types. Whole
edge-length laws are kept on the selected types. Discarded types return
no cycles and the integrated rank loss can be made arbitrarily small. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure
open Finset MeasureTheory MetricFamily Mesh Mesh.Poisson Mesh.Cutoff Exhaustion
open scoped Classical Topology
variable {I : Type*} (F : MetricFamily I) (adm : F.Admissible)
def truncation (s : Finset I) := Family.ofFamily (finitePart F s) (fun i => adm i.val)
def keptLabel (s : Finset I) (i : Fin (truncation F adm s).size) := ((Fintype.equivFin ↥s).symm i).val

theorem close_metric_part {r m η : ℝ} (rs : HasSum (typeRank F) r) (ms : HasSum (typeCost F) m) (ep : 0<η) :
    ∃ s : Finset I,let B := truncation F adm s
      B.rank≤r ∧ r-B.rank≤η ∧ B.cost≤m ∧ B.cycles≤Measure.sum (typeCycles F) := by
  obtain ⟨s,close⟩ := (rs.eventually_const_lt (sub_lt_self r ep)).exists
  refine ⟨s,?_⟩
  obtain ⟨rb,cb,cy⟩ := Family.of_budgets (finitePart F s) (fun i => adm i.val)
  have rEq : (truncation F adm s).rank=∑i∈s,typeRank F i := rb.trans (sum_coe_sort s (typeRank F))
  have cEq : (truncation F adm s).cost=∑i∈s,typeCost F i := cb.trans (sum_coe_sort s (typeCost F))
  change (truncation F adm s).rank≤r ∧ _ ∧ _ ∧ _
  rw [rEq,cEq]
  refine ⟨sum_le_hasSum s (fun i _ => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) rs,by linarith,
    sum_le_hasSum s (fun i _ => ?_) ms,cy.le.trans (finitePart_cycle_le F s)⟩
  exact integral_nonneg_of_ae ((adm i).2.2.1.mono (fun w hw => sum_nonneg fun e _ => (hw e).le))

end DistinctCycleLengths.Structure
