module
public import DistinctCycleLengths.StructureSplitFibers

/-! Folding the lighter side of any proper two-sum preserves the half-rank
bound on every child of the surviving skeleton. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.TwoSplit
open Finset RigidApex TwoTrees
open scoped Classical
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {g : E → V × V} (D : TwoSplit g)
variable {B W : E → Type*} (M : (i : E) → B i → External (W i) × External (W i))

abbrev foldedB (i : Option ↥D.left.edges) := deepEdges (fun j => B (D.asExpansion.edge j)) i
abbrev foldedW (i : Option ↥D.left.edges) := deepPrivate D.InnerFiber (fun j => W (D.asExpansion.edge j)) i

def folded := composeNetworks D.networks (fun j => M (D.asExpansion.edge j))

def foldedIso : EndpointIso (expand D.leftEnds (D.folded M)) (expand g M) :=
  EndpointIso.trans (⟨regroupEdges,regroupVertices,expanded_composition D.leftEnds D.networks _⟩ :
    EndpointIso _ _) (D.asExpansion.expand M)

variable [∀ i,Fintype (B i)] [∀ i,Fintype (W i)]

def sideRank := labelledRank D.right.ends + ∑ e ∈ D.right.edges,labelledRank (M e)

theorem folded_none_rank : labelledRank (D.folded M none) = D.sideRank M := by
  have step := composed_rank D.networks (fun j => M (D.asExpansion.edge j)) none
  refine step.trans ?_
  rw [←D.asNetwork.rank_eq]
  unfold sideRank
  congr 1
  exact sum_coe_sort D.right.edges (fun e => labelledRank (M e))

theorem folded_some_rank (i : ↥D.left.edges) : labelledRank (D.folded M (some i)) = labelledRank (M i.val) := by
  have step := composed_rank D.networks (fun j => M (D.asExpansion.edge j)) (some i)
  refine step.trans ?_
  change labelledRank unitNetwork + (∑ _ : PUnit,labelledRank (M i.val)) = _
  simp [labelledRank,External]

theorem side_rank_sum : D.sideRank M + D.flip.sideRank M = labelledRank (expand g M)-1 := by
  have es := card_union_of_disjoint D.disjoint
  rw [D.edgeCover,card_univ] at es
  have vs := card_union_add_card_inter D.left.verts D.right.verts
  rw [D.cover,D.shared,card_univ,card_pair D.distinct] at vs
  have net := sum_union (f := fun i => labelledRank (M i)) D.disjoint
  rw [D.edgeCover] at net
  rw [rank_expansion]
  change labelledRank D.right.ends + _ + (labelledRank D.left.ends +
    (∑ i ∈ D.left.edges,labelledRank (M i))) = _
  simp only [labelledRank,Fintype.card_coe] at *
  omega

include D in
theorem orient_lighter : ∃ Q : TwoSplit g,
    Fintype.card ↥Q.left.verts < Fintype.card V ∧ 2*Q.sideRank M ≤ labelledRank (expand g M)-1 := by
  have both := D.side_rank_sum M
  by_cases ok : 2*D.sideRank M ≤ labelledRank (expand g M)-1
  · exact ⟨D,by simpa only [Fintype.card_coe] using D.leftSmall,ok⟩
  · exact ⟨D.flip,by simpa only [Fintype.card_coe] using D.flip.leftSmall,by omega⟩

end DistinctCycleLengths.Structure.TwoSplit
