module
public import DistinctCycleLengths.V2KernelCensusScore
public import DistinctCycleLengths.V2KernelCensusDomain
import DistinctCycleLengths.V2KernelSixSource

/-! The least order in rank nine has one isomorphism class. Its two
uniform weights give score at least 20, above the required 3398/173. -/
@[expose] public section
namespace DistinctCycleLengths.V2.TwoState.Hull.Census
open Finset SimpleGraph RigidApex Mesh TwoTrees ReserveRows Kernels
open scoped Classical
noncomputable section

private def sixEdges : Edges 14 6 := (kernelFromPacked Six.graph).graph

private theorem six_source : HasReserve sixEdges (strongCredit sixEdges) := by
  have source := physical_score_target Six.graph 66 Six.rows Six.walks Six.chart 20
    Six.support Six.topology Six.mass Six.odd (by exact_mod_cast Six.score)
  change HasReserve sixEdges (20-scoreBaseline (14-6+1)) at source
  obtain ⟨P,conditions,total⟩ := source
  refine ⟨P,conditions,fun s => le_trans ?_ (total s)⟩
  change (3398/1557:ℝ)*((Fintype.card (Fin 14):ℝ)-Fintype.card (Fin 6)+1)-
    scoreBaseline ((Fintype.card (Fin 14):ℝ)-Fintype.card (Fin 6)+1) ≤ _
  norm_num [scoreBaseline]

private theorem six_model : ∀ x y : Fin 6, (underlying sixEdges).Adj x y ↔
    x ≠ y ∧ s(x,y) ≠ s((0:Fin 6),1) := by
  intro x y
  change (x≠y ∧ ∃ e, SameEnds (x,y) (sixEdges e)) ↔ _
  unfold SameEnds
  revert x y
  decide +kernel

theorem rank_nine_six_strong {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (six : Fintype.card V=6) (rank : sizeRank G=9) :
    HasReserve (ends G) (strongCredit (ends G)) := by
  classical
  obtain ⟨a,b,apart,only⟩ := order_six_missing_edge G six rank
  let label : Fin 6 ≃ V := (Fintype.equivFinOfCardEq six).symm
  obtain ⟨iso⟩ := missing_pair_isomorphism (underlying sixEdges) label (by decide : (0:Fin 6) ≠ 1)
    apart six_model only
  have loopless : ∀ i, (sixEdges i).1≠(sixEdges i).2 := by decide +kernel
  have unique : Function.Injective (edgeTag sixEdges) := by decide +kernel
  obtain ⟨physical⟩ := simple_relabelling loopless unique
  let L := graphRelabelling iso
  rw [←credit_relabelling L,←credit_relabelling physical]
  exact reserve_transport L (reserve_transport physical six_source)

end
end DistinctCycleLengths.V2.TwoState.Hull.Census
