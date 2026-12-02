module
public import DistinctCycleLengths.OpeningRigidRoster
public import DistinctCycleLengths.OpeningTreeBills
public import DistinctCycleLengths.StructureOpeningRank

/-! Converting finite geometric losses into the rank and rigid inventories
of a network. All thresholds share the same roster and each retained
node has a single owner. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRoster
open Finset Mesh Mesh.Subdivision RigidApex TwoTrees NetworkBudget
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)
def high (p : V→Prop) (K : ℕ) := (univ.filter (fun x => p x ∧ K<(Q.nets x).rank)).card
def bill (U : ℕ) : ℕ := 1+(U+1)*high Q (charged ρ Q.data) (U^2)+
  6*apexFees Q U + offFees Q U + high Q (direct Q) (U^2)

theorem bill_bound (U : ℕ) (hu : 4≤U) :
    bill Q U ≤ 6*(1+(U+1)*(ranks Q).select (U^2<·)+(branches Q).select (fun x => U≤2*x)) := by
  have ch := high_nodes Q (charged ρ Q.data) (U^2) (fun _ h => Or.inr (Or.inl h))
  have di := high_nodes Q (direct Q) (U^2) (fun _ h => Or.inr (Or.inr (Or.inl h)))
  have f := fees Q U hu
  have sc := Nat.mul_le_mul_left (U+1) ch
  have sd := (Nat.one_mul ((ranks Q).select (U^2<·))).symm.le.trans
    (Nat.mul_le_mul_right _ (show 1≤U+1 by omega))
  unfold bill high
  omega

variable {N : Network} (R : Realization N)
structure NodeOpening (U : ℕ) (c : ℝ) where
  output : RowOpening (networkGraph N)
  node : output.Entry ↪ R.positions
  allowed : ∀a,eligible R.diagram (node a)
  small : ∀a,(R.diagram.nets (node a)).rank≤U^2
  value : ∀a,output.entryValue a≤(R.diagram.nets (node a)).rank
  loss : (N.rank:ℝ)-(output.rowRank:ℝ)≤c*(bill R.diagram U:ℝ)

def NodeOpenings : Prop := ∃ c : ℝ,0≤c ∧ ∀ N : Network,∃ R : Realization N,∀ U : ℕ,4≤U →
  Nonempty (NodeOpening R U c)

def NodeOpening.finish {U : ℕ} {c : ℝ} (O : NodeOpening R U c) (cp : 0≤c) (hu : 4≤U) :
    GraphOpening (networkGraph N) (ranks R.diagram) (branches R.diagram) (U^2) U (6*c) := by
  let own (a : O.output.Entry) := index R.diagram (O.node a)
  have h (a) : (ranks R.diagram).size (own a)=(R.diagram.nets (O.node a)).rank :=
    index_value R.diagram _ (O.allowed a)
  have below (a) := (O.value a).trans_eq (h a).symm
  have L : EndpointIso N.graph (networkGraph N) :=
    ⟨Equiv.refl _,Fintype.equivFin _,fun _ => rfl⟩
  refine ⟨O.output,own,below,(fun a => (h a).trans_le (O.small a)),?_,?_,?_⟩
  · exact charge_of_injection _ _ own ((index_injective R.diagram).comp O.node.injective) below
  · apply O.output.rank_le
    simpa [MetricTrees.spans,Whole] using L.whole N.connected
  · have b := bill_bound R.diagram U hu
    have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b : (_:ℝ)≤_) cp
    rw [TreePieces.network_order]
    push_cast at t
    linarith only [O.loss,t]

theorem network_openings_of_nodes (H : DeletionInputs) (nodes : NodeOpenings) : NetworkOpenings := by
  obtain ⟨c,cp,source⟩ := nodes
  refine ⟨6*c,24006,by positivity,by norm_num,?_⟩
  intro N
  obtain ⟨R,all⟩ := source N
  refine ⟨ranks R.diagram,branches R.diagram,?_,fun U h => ⟨(all U h).some.finish R cp h⟩⟩
  have a := ranks_total R.diagram H
  have b := branches_total R.diagram H
  rw [R.rootGraph] at a b
  exact_mod_cast (show (ranks R.diagram).total+(branches R.diagram).total≤24006*N.paths by omega)

end DistinctCycleLengths.Structure.NetworkRoster
end
