module
public import DistinctCycleLengths.RigidStandardInputs
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Shortest connecting paths for the Barnette–Grünbaum augmentation of
a prescribed subdivision. The forbidden vertices are deleted first. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem connect_after_removing (G : SimpleGraph V) {k : ℕ} (rigid : VertexConnectivity G k)
    (r : Finset V) (few : r.card<k) : (G.induce (rᶜ:Set V)).Connected := by
  classical
  let H := G.induce (rᶜ:Set V)
  have one : Nonempty (↑(rᶜ:Set V)) := by
    obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
      (s := r) (t := univ) (by simpa using few.trans rigid.1)
    exact ⟨⟨u,hu⟩⟩
  constructor
  intro u v
  let c (z : V) := if h : z∉r then decide (H.Reachable u ⟨z,h⟩) else false
  have eval (z : ↑(rᶜ:Set V)) : c z.val=decide (H.Reachable u z) := by simp [c,show z.val∉r from z.property]
  have aligned (a) (ha : a∉r) (b) (hb : b∉r) (edge : G.Adj a b) : c a=c b := by
    let j : ↑(rᶜ:Set V) := ⟨a,ha⟩
    let l : ↑(rᶜ:Set V) := ⟨b,hb⟩
    have adj : H.Adj j l := edge
    exact (eval j).trans (((decide_eq_decide).mpr
      ⟨fun p => p.trans adj.reachable,fun p => p.trans adj.symm.reachable⟩).trans (eval l).symm)
  have same := rigid.2 r few c aligned u.val u.property v.val v.property
  rw [eval,eval] at same
  simpa only [SimpleGraph.Reachable.refl,decide_true,true_eq_decide_iff] using same

omit [Fintype V] [DecidableEq V] in
theorem between_sets_path (G : SimpleGraph V) (conn : G.Connected) (A B : Set V)
    (left : A.Nonempty) (right : B.Nonempty) :
    ∃ a∈A, ∃ b∈B, ∃ p : G.Walk a b, p.IsPath ∧
      ∀ z∈p.support,(z∈A → z=a) ∧ (z∈B → z=b) := by
  classical
  let lengths := {n : ℕ | ∃ a∈A, ∃ b∈B, ∃ p : G.Walk a b,p.length=n}
  have non : lengths.Nonempty := by
    obtain ⟨a,ha⟩ := left;obtain ⟨b,hb⟩ := right
    obtain ⟨p⟩ := conn a b
    exact ⟨_,a,ha,b,hb,p,rfl⟩
  obtain ⟨a,ha,b,hb,p,eq⟩ := Nat.sInf_mem non
  have min {x y : V} (hx : x∈A) (hy : y∈B) (q : G.Walk x y) : p.length≤q.length :=
    eq ▸ Nat.sInf_le (s := lengths) ⟨x,hx,y,hy,q,rfl⟩
  have shortest : p.length=G.dist a b := by
    obtain ⟨q,hq⟩ := conn.exists_walk_length_eq_dist a b
    exact le_antisymm ((min ha hb q).trans_eq hq) (G.dist_le p)
  refine ⟨a,ha,b,hb,p,?_,?_⟩
  · exact p.isPath_of_length_eq_dist shortest
  · intro z hz
    constructor
    · intro h;by_contra ne
      exact (p.length_dropUntil_lt_length hz ne).not_ge (min h hb (p.dropUntil z hz))
    · intro h;by_contra ne
      exact (p.length_takeUntil_lt_length hz ne).not_ge (min ha h (p.takeUntil z hz))

theorem ear_avoiding (G : SimpleGraph V) {k : ℕ} (rigid : VertexConnectivity G k)
    (r : Finset V) (few : r.card<k) (A B : Set V) (left : (A \ (r:Set V)).Nonempty)
    (right : (B \ (r:Set V)).Nonempty) :
    ∃ a∈A, ∃ b∈B, ∃ p : G.Walk a b, p.IsPath ∧
      (∀ z∈p.support,z∉r) ∧ ∀ z∈p.support,(z∈A → z=a) ∧ (z∈B → z=b) := by
  let H := G.induce (rᶜ:Set V)
  let f := SimpleGraph.Embedding.induce (G := G) (rᶜ:Set V)
  obtain ⟨u,hu,ru⟩ := left;obtain ⟨v,hv,rv⟩ := right
  obtain ⟨a,ha,b,hb,p,path,avoid⟩ := between_sets_path H (connect_after_removing G rigid r few)
    (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) ⟨⟨u,ru⟩,hu⟩ ⟨⟨v,rv⟩,hv⟩
  refine ⟨a.val,ha,b.val,hb,p.map f.toHom,path.map f.injective,?_,?_⟩
  · intro z hz
    change z ∈ (p.map f.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact j.property
  · intro z hz
    change z ∈ (p.map f.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact ⟨fun h => congrArg Subtype.val ((avoid j hj).1 h),
      fun h => congrArg Subtype.val ((avoid j hj).2 h)⟩

end DistinctCycleLengths.RigidApex
