module
public import DistinctCycleLengths.StructureOffspokeCharges
public import DistinctCycleLengths.StructureForestRecovery
public import DistinctCycleLengths.OpeningLocalFees

/-! Opening a marked rigid frame into independent, filled station
trees and separate positive children, with the local pruning fee. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees SimpleGraph Mesh Mesh.EarCount Stations NetworkBudget
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {P : Type} {d n : ℕ} {G : Edges d n} {x y : Fin n} (D : MarkedRigid G x y)
variable (N : P→Network) (idx : Fin d→P) (K : ℕ)

theorem marked_rigid_layout (fallback : P) : ∃ L : RigidLayout N idx G K,
    sizeRank D.F.graph+(∑ i,(N (idx i)).rank) ≤ L.recovered+
      2*(6*apexNumber D.F.graph+(MarkedRim.off D N idx).card+(MarkedRim.high N idx K).card) := by
  obtain ⟨_,sup,v,max⟩ := max_degree_data D.F.graph D.F.rigid
  obtain ⟨T,sub,ht⟩ := (rigid_apex_skeleton D.F.graph D.F.rigid v).2.2.2.1
  let M := MarkedRim.forest D v N idx K T sub ht
  let L := M.layout fallback
  refine ⟨L,?_⟩
  have recovery := M.recovery fallback
  have lost := MarkedRim.lost_spokes D v N idx K
  have bad := MarkedRim.bad_bound D v N idx T sub max
  have components := components_of_removal T (MarkedRim.mask D v N idx T sub) ht.connected
  rw [MarkedRim.deleted_eq] at components
  have rows := Fintype.card_le_of_injective (fun c : M.Rows fallback => c.val) Subtype.val_injective
  change Fintype.card (M.Rows fallback)≤Fintype.card (MarkedRim.mask D v N idx T sub).ConnectedComponent at rows
  change L.recovered+Fintype.card (M.Rows fallback)=(∑ i,(N (idx i)).rank)+(MarkedRim.light D v N idx K).card at recovery
  have a := D.apex_positive
  have degree : sizeRank D.F.graph+1=apexNumber D.F.graph+D.F.graph.degree v := by
    unfold apexNumber; omega
  omega

namespace NetworkRecursion
open NetworkRoster
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)
variable {x : V} (Z : Frame ρ Q.nets x) (D : MarkedRigid Z.graph Z.left Z.right)

theorem rigid_layout_at (U : ℕ) (hv : Q.view x=.internal Z) (shape : Z.shape=.rigid D)
    (large : U<sizeRank D.F.graph) : ∃ L : RigidLayout Q.nets (fun i => (Z.child i).val) Z.graph (U^2),
    (Q.nets x).rank+1 ≤ L.recovered+2*localFee Q U x := by
  let idx (j : Fin Z.d) := (Z.child j).val
  have ri : rigid Q x := by simp [rigid,hv,NodeView.stats,Frame.stats,shape]
  have yes : x∈big Q U := by simpa [big,ri,hv,NodeView.stats,Frame.stats,shape] using large
  have ij : Function.Injective idx := Subtype.val_injective.comp Z.child.injective
  have disj (j) (hj : j∈MarkedRim.off D Q.nets idx) : idx j∈off Q x := by
    obtain ⟨dir,ex⟩ := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨(Z.child j).property,?_,ex⟩
    simpa only [hv,NodeView.stats,Frame.stats,shape] using (show Z.disjointChild D (idx j) from ⟨j,rfl,dir⟩)
  have oc := card_le_card_of_injOn idx disj (fun _ _ _ _ eq => ij eq)
  have hc : (MarkedRim.high Q.nets idx (U^2)).card≤directCount Q (U^2) x := by
    apply card_le_card_of_injOn idx _ (fun _ _ _ _ eq => ij eq)
    intro j hj
    exact mem_filter.mpr ⟨(Z.child j).property,(mem_filter.mp hj).2⟩
  obtain ⟨L,base⟩ := marked_rigid_layout D Q.nets idx (U^2) x
  refine ⟨L,?_⟩
  have rank := Z.rigid_rank D
  rw [←Z.sum_children] at rank
  change _≤sizeRank _+∑ i,(Q.nets (idx i)).rank at rank
  have actual : (Q.view x).stats.a=apexNumber D.F.graph := by simp [hv,NodeView.stats,Frame.stats,shape]
  simp only [localFee,yes,ri,ite_true,actual]
  omega

end NetworkRecursion
end DistinctCycleLengths.Structure
