module
public import DistinctCycleLengths.RigidDegreeBounds

/-! Two successive runs of removable-edge reductions. The external
graph theorem about removable edges is isolated as a hypothesis; rank,
degree and cycle counts in the run are computed from the actual graphs. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical

structure Skeleton where
  n : ℕ
  graph : SimpleGraph (Fin n)
  rigid : VertexConnectivity graph 3

abbrev Skeleton.Edge (F : Skeleton) := F.graph.edgeSet
abbrev Skeleton.Cycles (F : Skeleton) := ↥(actualCycles F.graph)

structure Reduction (F : Skeleton) (mark : F.Edge) where
  remove : F.Edge
  different : remove ≠ mark
  next : Skeleton
  newMark : next.Edge
  rank_drop : sizeRank F.graph ≤ sizeRank next.graph + 3
  degrees : maxDegree next.graph ≤ maxDegree F.graph
  lift : next.Cycles ↪ F.Cycles
  avoids : ∀ c, remove ∉ (lift c).val
  keeps : ∀ c, newMark ∈ c.val → mark ∈ (lift c).val

/-- Analytic inputs from the two cited graph results. The removable-edge
part asks for an avoiding lift of actual cycle sets, not for any estimate
on the numbers of such sets. -/
structure DeletionInputs : Prop where
  disjoint : ∀ (F : Skeleton) (e f : F.Edge), disjointEdges F.graph e f →
    sizeRank F.graph-1 ≤ (cyclePairs (ends F.graph) e f).card
  removable : ∀ (F : Skeleton) (mark : F.Edge), 7 ≤ apexNumber F.graph →
    Nonempty (Reduction F mark)

/-- The deletion runs only require the smaller simultaneous-cycle count.
The stronger estimate for disjoint edges is used separately in the rooted budget. -/
structure ApexInputs : Prop where
  pairs : ∀ (F : Skeleton) (e f : F.Edge), e≠f →
    apexNumber F.graph ≤ (cyclePairs (ends F.graph) e f).card
  removable : ∀ (F : Skeleton) (mark : F.Edge), 7≤apexNumber F.graph →
    Nonempty (Reduction F mark)

theorem DeletionInputs.apexInputs (H : DeletionInputs) : ApexInputs :=
  ⟨fun F _ _ => all_pairs_lower F.graph F.rigid (H.disjoint F),H.removable⟩

private theorem sum_injections {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → C) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)
    (dis : ∀ a b, f a ≠ g b) : Fintype.card A + Fintype.card B ≤ Fintype.card C := by
  have inj : Function.Injective (Sum.elim f g) := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (hf eq)
    · exact (dis a b eq).elim
    · exact (dis b a eq.symm).elim
    · exact congrArg Sum.inr (hg eq)
  simpa using Fintype.card_le_of_injective _ inj

namespace Reduction
variable {F : Skeleton} {e : F.Edge} (D : Reduction F e)

theorem apex_drop : apexNumber F.graph ≤ apexNumber D.next.graph + 3 := by
  have h := D.rank_drop
  have d := D.degrees
  have b := (max_degree_data D.next.graph D.next.rigid).2.1
  unfold apexNumber
  omega

theorem marked_partition :
    (cyclePairs (ends F.graph) e D.remove).card + (markedCycles D.next.graph D.newMark).card ≤
      (markedCycles F.graph e).card := by
  let A := cyclePairs (ends F.graph) e D.remove
  let B := markedCycles D.next.graph D.newMark
  let C := markedCycles F.graph e
  have goodA (a : ↥A) : a.val ∈ C ∧ D.remove ∈ a.val := by
    have h := a.property
    simpa [A,B,C,cyclePairs,markedCycles,actualCycles,and_assoc] using h
  have goodB (b : ↥B) : b.val ∈ actualCycles D.next.graph ∧ D.newMark ∈ b.val := mem_filter.mp b.property
  let f (a : ↥A) : ↥C := ⟨a.val,(goodA a).1⟩
  let liftB (b : ↥B) := D.lift ⟨b.val,(goodB b).1⟩
  let g (b : ↥B) : ↥C := ⟨(liftB b).val,mem_filter.mpr ⟨(liftB b).property,D.keeps _ (goodB b).2⟩⟩
  have ig : Function.Injective g := by
    intro b c h
    have eq : liftB b = liftB c := Subtype.ext (congrArg (fun v : ↥C => v.val) h)
    exact Subtype.ext (congrArg (fun z : D.next.Cycles => z.val) (D.lift.injective eq))
  have dis (a b) (h : f a = g b) : False := by
    have eq : a.val = (liftB b).val := congrArg Subtype.val h
    exact D.avoids _ (eq ▸ (goodA a).2)
  simpa only [Fintype.card_coe] using sum_injections f g
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥C => z.val) h)) ig dis

theorem total_partition :
    (markedCycles F.graph D.remove).card + (actualCycles D.next.graph).card ≤ (actualCycles F.graph).card := by
  let A := markedCycles F.graph D.remove
  let f (s : ↥A) : F.Cycles := ⟨s.val,(mem_filter.mp s.property).1⟩
  have dis (a : ↥A) (b : D.next.Cycles) (h : f a = D.lift b) : False := by
    have eq : a.val = (D.lift b).val := congrArg Subtype.val h
    exact D.avoids b (eq ▸ (mem_filter.mp a.property).2)
  simpa only [Fintype.card_coe] using sum_injections f D.lift
    (fun _ _ h => Subtype.ext (congrArg (fun z : F.Cycles => z.val) h)) D.lift.injective dis
end Reduction

private theorem has_edge (F : Skeleton) : Nonempty F.Edge := by
  have neV : Nonempty (Fin F.n) := Fintype.card_pos_iff.mp (by have := F.rigid.1; omega)
  let x := neV.some
  have dp := degree_lower F.graph F.rigid x
  have pos : 0<Fintype.card (F.graph.neighborSet x) := by rw [F.graph.card_neighborSet_eq_degree]; omega
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp pos
  exact ⟨⟨s(x,y.val),y.property⟩⟩

theorem marked_run_from_pairs (H : ApexInputs) {r : ℕ} (hr : 7≤r) (k : ℕ) (F : Skeleton)
    (mark : F.Edge) (size : r+3*k ≤ apexNumber F.graph) :
    k*r ≤ (markedCycles F.graph mark).card := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    obtain ⟨D⟩ := H.removable F mark (by omega)
    have sub := ih D.next D.newMark (by have := D.apex_drop; omega)
    have both := H.pairs F _ _ D.different.symm
    have add := D.marked_partition
    rw [Nat.succ_mul]
    omega

theorem marked_run (H : DeletionInputs) {r : ℕ} (hr : 7≤r) (k : ℕ) (F : Skeleton)
    (mark : F.Edge) (size : r+3*k ≤ apexNumber F.graph) :
    k*r ≤ (markedCycles F.graph mark).card :=
  marked_run_from_pairs H.apexInputs hr k F mark size

theorem total_run_from_pairs (H : ApexInputs) {r : ℕ} (hr : 7≤r) (l k : ℕ) (F : Skeleton)
    (size : r+3*l+3*k ≤ apexNumber F.graph) : k*(l*r) ≤ (actualCycles F.graph).card := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    obtain ⟨mark⟩ := has_edge F
    obtain ⟨D⟩ := H.removable F mark (by omega)
    have sub := ih D.next (by have := D.apex_drop; omega)
    have first := marked_run_from_pairs H hr l F D.remove (by omega)
    have add := D.total_partition
    rw [Nat.succ_mul]
    omega

theorem total_run (H : DeletionInputs) {r : ℕ} (hr : 7≤r) (l k : ℕ) (F : Skeleton)
    (size : r+3*l+3*k ≤ apexNumber F.graph) : k*(l*r) ≤ (actualCycles F.graph).card :=
  total_run_from_pairs H.apexInputs hr l k F size

end DistinctCycleLengths.RigidApex
