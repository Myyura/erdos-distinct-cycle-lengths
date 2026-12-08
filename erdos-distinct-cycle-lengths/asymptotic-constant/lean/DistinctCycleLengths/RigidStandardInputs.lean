module
public import DistinctCycleLengths.RigidSmoothedLift

/-! The two external statements in the conventional form for 3-connected
simple graphs. Su's bound yields at least two distinct removable edges
at order seven and above, outside both exceptional small wheels. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical

def Removable (F : Skeleton) (e : F.Edge) : Prop := Nonempty (SmoothedDeletion F e)

theorem order_of_apex (F : Skeleton) (big : 7≤apexNumber F.graph) : 7≤F.n := by
  obtain ⟨_,deg,v,max⟩ := max_degree_data F.graph F.rigid
  have hr := rank_delete F.graph v
  rw [rank_eq_cast F.graph F.rigid,max] at hr
  have e := (Deleted F.graph v).card_edgeFinset_le_card_choose_two
  let d := Fintype.card (Off v)
  have lt : d<F.n := by
    have h := Fintype.card_lt_of_injective_not_surjective (f := (Subtype.val : Off v → Fin F.n))
      Subtype.val_injective (fun onto => by obtain ⟨x,xv⟩ := onto v;exact x.property xv)
    simpa only [Fintype.card_fin] using h
  change _ ≤ d.choose 2 at e
  change ((Deleted F.graph v).edgeFinset.card:ℤ)-(d:ℤ)+1=_ at hr
  unfold apexNumber at big
  by_contra! small
  have nd : d≤5 := by omega
  have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  have cap : (d.choose 2 : ℤ)-(d:ℤ)+1 ≤ 6 := by
    rcases cases with h|h|h|h|h|h <;> rw [h] <;> decide
  omega

def TwoRemovableEdges : Prop := ∀ F : Skeleton, 7≤F.n →
  ∃ e f : F.Edge,e≠f ∧ Removable F e ∧ Removable F f

def IndependentPairBound : Prop := ∀ (F : Skeleton) (e f : F.Edge), disjointEdges F.graph e f →
    sizeRank F.graph-1 ≤ (cyclePairs (ends F.graph) e f).card

theorem deletionInputs_of_standard (pairs : IndependentPairBound) (two : TwoRemovableEdges) :
    DeletionInputs := by
  refine ⟨pairs,?_⟩
  intro F mark large
  obtain ⟨e,f,diff,⟨A⟩,⟨B⟩⟩ := two F (order_of_apex F large)
  by_cases eq : e=mark
  · exact ⟨B.reduction mark (eq ▸ diff.symm)⟩
  · exact ⟨A.reduction mark eq⟩

end DistinctCycleLengths.RigidApex
