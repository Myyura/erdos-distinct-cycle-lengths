module
public import DistinctCycleLengths.OpeningPassiveSeries
public import DistinctCycleLengths.StructureLargeRigidLayout

/-! Classification of every node of a rooted graph representation.
A charged small node stops; unary series and parallel frames preserve
their live stations. Large rigid frames use their pruned forest. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset Mesh Mesh.Subdivision Mesh.EarCount RigidApex TwoTrees NetworkBudget NetworkRoster
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V} (Q : RootedExpansion ρ)
variable {x : V} (Z : Frame ρ Q.nets x)

theorem frame_no_loop (i : Fin Z.d) : (Z.graph i).1≠(Z.graph i).2 := by
  cases hs : Z.shape with
  | series path => exact path_no_loop Z path i
  | parallel ends =>
    rcases ends i with h|h
    · simpa [h] using Z.distinct
    · simpa [h] using Z.distinct.symm
  | rigid D =>
    let e := D.child i
    have edge : s((ends D.F.graph e).1,(ends D.F.graph e).2)=e.val := e.val.out_eq
    have ne := (D.F.graph.mem_edgeSet.mp (edge.symm ▸ e.property)).ne
    have inc := D.incidence e
    have lab : D.edge e=i.succ := D.edge.apply_symm_apply _
    rw [lab] at inc
    change SameEnds (onEnds D.vertex (ends D.F.graph e)) (Z.graph i) at inc
    intro loop
    rcases inc with h|h
    · exact ne (D.vertex.injective ((congrArg Prod.fst h).trans (loop.trans (congrArg Prod.snd h).symm)))
    · exact ne (D.vertex.injective ((congrArg Prod.fst h).trans (loop.symm.trans (congrArg Prod.snd h).symm)))

def detachedLayout (K : ℕ) : RigidLayout Q.nets (fun i => (Z.child i).val) Z.graph K where
  rows := PEmpty
  piece j := nomatch j
  filled j := nomatch j
  transfer j := nomatch j
  detached := univ
  separate j := nomatch j
  avoids j := nomatch j
  slot := {toFun := fun j => PEmpty.elim j.1,inj' := fun j => PEmpty.elim j.1}
  owner j := nomatch j.1
  small j := nomatch j.1
  slot_outside j := nomatch j.1

theorem detached_recovery (K : ℕ) : (detachedLayout Q Z K).recovered=∑i,(Z.next i).rank := by
  simp [detachedLayout,RigidLayout.recovered,Frame.next]

def LayoutGlue (U : ℕ) : Prop := ∀ x (Z : Frame ρ Q.nets x)
    (L : RigidLayout Q.nets (fun i => (Z.child i).val) Z.graph (U^2)),
    (∀i,(Z.graph i).1≠(Z.graph i).2) →
    (∀a,eligible Q (Z.child (L.slot a)).val) →
    (Q.nets x).rank+1 ≤ L.recovered+2*localFee Q U x →
    (∀ i : ↥L.detached,State Q U 2 (Z.child i.val).val) → Nonempty (State Q U 2 x)

private theorem pay_charged (U : ℕ) (charge : charged ρ Q.data x) (large : U^2<(Q.nets x).rank) :
    U+1≤localFee Q U x := by
  simp only [localFee,charge,large,and_self,ite_true]
  omega

theorem classify_states (U : ℕ) (glue : LayoutGlue Q U) (x : V) : Nonempty (State Q U 2 x) := by
  classical
  apply descendants_induction Q _ _ x
  intro x smaller
  by_cases stop : eligible Q x ∧ (Q.nets x).rank≤U^2
  · exact ⟨State.stop _ _ x stop.1 stop.2⟩
  have pos : 0<(Q.nets x).rank := by
    by_contra! zero
    have eq := Nat.eq_zero_of_le_zero zero
    exact stop ⟨Or.inr (Or.inr (Or.inr eq)),by omega⟩
  have chargeFee (ch : charged ρ Q.data x) : U+1≤localFee Q U x :=
    pay_charged Q U ch (lt_of_not_ge (fun h => stop ⟨Or.inr (Or.inl ch),h⟩))
  cases hv : Q.view x with
  | edge realEdge _ =>
    change 0<(Q.nets x).edgeCount+1-((Q.nets x).insideCount+2) at pos
    omega
  | internal Z =>
    let get (i : Fin Z.d) := (smaller (Z.child i).val (Z.child i).property).some
    have make (L : RigidLayout Q.nets (fun i => (Z.child i).val) Z.graph (U^2))
        (allow : ∀a,eligible Q (Z.child (L.slot a)).val)
        (pay : (Q.nets x).rank+1≤L.recovered+2*localFee Q U x) :
        Nonempty (State Q U 2 x) :=
      glue x Z L (frame_no_loop Q Z) allow pay (fun i => get i.val)
    have detach (pay : (Q.nets x).rank+1≤(∑ i,(Z.next i).rank)+2*localFee Q U x) : Nonempty (State Q U 2 x) :=
      make (detachedLayout Q Z _) (fun a => PEmpty.elim a.1) (by rwa [detached_recovery])
    cases hs : Z.shape with
    | parallel ends => exact ⟨parallel_state Z ends get⟩
    | series path =>
      have rank := Z.series_rank path
      rw [←Z.sum_children] at rank
      change (Q.nets x).rank≤∑i,(Z.next i).rank at rank
      obtain ⟨i,pt⟩ : ∃i,0<(Z.next i).rank := by
        by_contra! no
        have eq := sum_eq_zero (s:=univ) (fun j _ => Nat.eq_zero_of_le_zero (no j))
        omega
      by_cases other : ∃j,j≠i ∧ 0<(Z.next j).rank
      · obtain ⟨j,diff,jp⟩ := other
        have ch : charged ρ Q.data x := by
          refine Or.inr ⟨?_,⟨(Z.child i).val,(Z.child i).property,(Z.child j).val,(Z.child j).property,?_,?_,?_⟩⟩
          · simp [RootedExpansion.data,hv,NodeView.stats,Frame.stats,hs]
          · exact fun eq => diff (Z.child.injective (Subtype.ext eq.symm))
          · exact pt.trans_le (Q.data.child_rank _)
          · exact jp.trans_le (Q.data.child_rank _)
        have fee := chargeFee ch
        exact detach (by omega)
      · exact ⟨unary_state Z i path (fun j hj => Nat.eq_zero_of_not_pos (fun yes => other ⟨j,hj,yes⟩)) (get i)⟩
    | rigid D =>
      have ri : rigid Q x := by simp [rigid,hv,NodeView.stats,Frame.stats,hs]
      by_cases big : U<sizeRank D.F.graph
      · obtain ⟨L,pay⟩ := rigid_layout_at Q Z D U hv hs big
        exact make L (fun a => Or.inr (Or.inr (Or.inl ⟨x,ri,(Z.child _).property⟩))) pay
      · have fee := chargeFee (Or.inl ri)
        have rank := Z.rigid_rank D
        rw [←Z.sum_children] at rank
        change (Q.nets x).rank+1≤sizeRank D.F.graph+∑i,(Z.next i).rank at rank
        exact detach (by omega)

end DistinctCycleLengths.Structure.NetworkRecursion
end
