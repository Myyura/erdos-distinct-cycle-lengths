module
public import DistinctCycleLengths.OpeningForest

/-! The two finite stages of the structural lemma. Opening the large
networks on the initial pruned trees suffices for every finite block and
hence for the entire measured sequence in Lemma 4.6. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure
open Finset Mesh RigidApex NetworkBudget Exhaustion

theorem graph_openings_of_networks (inputs : DeletionInputs) (openings : NetworkOpenings) : GraphOpenings := by
  obtain ⟨A,D,Ap,Dp,nets⟩ := openings
  intro κ kp
  let L := centerLoss κ
  let W := centerPaths κ
  have Lp : 0≤L := centerLoss_nonneg kp.le
  have Wp : 0≤W := centerPaths_nonneg kp.le
  refine ⟨L+(A+1),(D+1)*W,by positivity,by positivity,?_⟩
  intro m n G cyclic cap
  obtain ⟨T,upper,deficit,paths,_⟩ := first_centroid_pruning inputs G cyclic kp.le cap
  choose r q bill make using fun (i : Fin T.size) (j : Fin (T.tree i).row.stationCount) =>
    nets ((T.tree i).net j)
  have supply := (Forest.resource T r q D bill).trans
    (mul_le_mul_of_nonneg_left paths (show 0≤D+1 by positivity))
  have rb : 0≤((Forest.ranks T r).total:ℝ) := Nat.cast_nonneg _
  have qb : 0≤((Forest.branches T q).total:ℝ) := Nat.cast_nonneg _
  refine ⟨Forest.ranks T r,Forest.branches T q,?_,?_,?_⟩
  · exact (le_add_of_nonneg_right qb).trans (supply.trans_eq (mul_assoc ..).symm)
  · exact (le_add_of_nonneg_left rb).trans (supply.trans_eq (mul_assoc ..).symm)
  intro U hu
  let O i j := (make i j U hu).some
  let P := Forest.packet T r q O
  refine ⟨⟨P.output,P.owner,P.below,P.retained,P.charge,(Forest.upper T r q O).trans upper,?_⟩⟩
  let Z := ((U:ℝ)+1)*((Forest.ranks T r).select (U^2<·):ℝ)+
    ((Forest.branches T q).select (fun s => U≤2*s):ℝ)
  have Zp : 0≤Z := by dsimp [Z]; positivity
  have all : (T.rank:ℝ)-(P.output.rowRank:ℝ)≤(A+1)*Z := Forest.deficit T r q O Ap
  rw [add_assoc 1]
  change ((m+1-n:ℕ):ℝ)-(P.output.rowRank:ℝ)≤(L+(A+1))*(1+Z)
  change ((m+1-n:ℕ):ℝ)-(T.rank:ℝ)≤L at deficit
  nlinarith only [deficit,all,mul_nonneg Lp Zp,Ap]

theorem structure_of_network_openings (inputs : DeletionInputs) (openings : NetworkOpenings) : Structure46 :=
  structure_of_graph_openings (graph_openings_of_networks inputs openings)

end DistinctCycleLengths.Structure
end
