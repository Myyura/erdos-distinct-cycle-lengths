module
public import DistinctCycleLengths.OpeningDetachedOwners
public import DistinctCycleLengths.OpeningFinished

/-! The children detached by a local opening pay for their own closed
rows. Summing over their disjoint subtrees charges the parent fee once. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion.Detached
open Finset Mesh RigidApex TwoTrees NetworkBudget NetworkRoster Stations
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} {Q : RootedExpansion ρ} {x : V}
variable {U : ℕ} (Z : Frame ρ Q.nets x) (L : Layout (U:=U) Z)
variable (p : ∀i : ↥L.detached,State Q U 2 (Z.child i.val).val)
variable (nl : ∀i,(Z.graph i).1≠(Z.graph i).2)

theorem credit : (Part Z L p nl).credit =
    (∑r,((L.piece r).credit Q.nets-1))+
    ∑i : ↥L.detached,∑j : (p i).toPieces.Kept,(p i).toPieces.contribution j.val := by
  let g (t : (i : ↥L.detached) × (p i).toPieces.Kept) := (p t.1).toPieces.contribution t.2.val
  let f := Sum.elim (fun r => (L.piece r).credit Q.nets-1) g
  have eq (r : Row Z L p) : ((Part Z L p nl).spine (some r)).credit Q.nets-1 = f r := by cases r <;> rfl
  have zero : ((Part Z L p nl).spine none).credit Q.nets=0 := by
    change StationSpine.credit Q.nets (StationSpine.hole (P:=V))=0
    simp [StationSpine.credit,StationSpine.hole]
  rw [Pieces.credit,zero,add_zero]
  change (∑r : Row Z L p, _)=_
  simp_rw [eq]
  rw [Fintype.sum_sum_type f]
  congr 1
  exact Fintype.sum_sigma g

def state (per : ∀a,eligible Q (Z.child (L.slot a)).val)
    (balance : (Q.nets x).rank+1≤L.recovered+2*localFee Q U x) : State Q U 2 x := by
  refine ⟨Part Z L p nl,separate Z L p nl,injective Z L p nl,desc Z L p nl,allowed Z L p nl per,small Z L p nl,?_⟩
  let fee (i : Fin Z.d) := ∑ y∈below (ρ:=ρ) (Z.child i).val,localFee Q U y
  let saved (i : ↥L.detached) := ∑j : (p i).toPieces.Kept,(p i).toPieces.contribution j.val
  have each (i : ↥L.detached) : (Q.nets (Z.child i.val).val).rank ≤ saved i+2*fee i.val := by
    have h : (Q.nets (Z.child i.val).val).rank+1≤(p i).toPieces.credit+2*fee i.val := (p i).bound
    have k : (p i).toPieces.credit≤saved i+1 := (p i).toPieces.finish_cost
    omega
  have spent := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_add_distrib (f:=saved),←mul_sum,Finset.sum_coe_sort L.detached (fun i => (Q.nets (Z.child i).val).rank)] at spent
  have subset : (∑i : ↥L.detached,fee i.val)≤∑i,fee i := by
    rw [sum_coe_sort]; exact sum_le_sum_of_subset (subset_univ _)
  have total : (∑ y∈below (ρ:=ρ) x,localFee Q U y)=localFee Q U x+∑ i,fee i := by
    rw [subtree_sum Q,←Z.sum_children]
  rw [total,credit]
  change (Q.nets x).rank+1≤(∑r,((L.piece r).credit Q.nets-1))+
    (∑i∈L.detached,(Q.nets (Z.child i).val).rank)+2*localFee Q U x at balance
  change _≤(∑r,((L.piece r).credit Q.nets-1))+(∑i,saved i)+2*(localFee Q U x+∑i,fee i)
  omega

end DistinctCycleLengths.Structure.NetworkRecursion.Detached
