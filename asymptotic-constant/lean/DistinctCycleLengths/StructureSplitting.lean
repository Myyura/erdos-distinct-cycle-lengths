module
public import DistinctCycleLengths.StructureTwoCut
public import DistinctCycleLengths.RigidPathExistence

/-! Proper two-vertex cuts give smaller biconnected graphs on both sides.
Their real edges partition the input and each augmented side has precisely one
new virtual edge. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex
open scoped Classical
universe u v
variable {E : Type u} {V : Type v} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {G : E → V × V}

structure TwoSplit (G : E → V × V) where
  left : Part G
  right : Part G
  a : V
  b : V
  distinct : a ≠ b
  shared : left.verts ∩ right.verts = {a,b}
  cover : left.verts ∪ right.verts = univ
  edgeCover : left.edges ∪ right.edges = univ
  disjoint : Disjoint left.edges right.edges
  leftSmall : left.verts.card < Fintype.card V
  rightSmall : right.verts.card < Fintype.card V

namespace TwoSplit
variable (D : TwoSplit G)
def leftEnds := augment D.left ⟨D.a, (mem_inter.mp (D.shared ▸ mem_insert_self ..)).1⟩
  ⟨D.b,(mem_inter.mp (D.shared ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
def rightEnds := augment D.right ⟨D.a, (mem_inter.mp (D.shared ▸ mem_insert_self ..)).2⟩
  ⟨D.b,(mem_inter.mp (D.shared ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩

theorem children (h : BiconnectedOn G univ univ) :
    BiconnectedOn D.leftEnds univ univ ∧ BiconnectedOn D.rightEnds univ univ := by
  have ab : D.a ∈ D.left.verts ∩ D.right.verts := D.shared ▸ mem_insert_self ..
  have bb : D.b ∈ D.left.verts ∩ D.right.verts := D.shared ▸ mem_insert_of_mem (mem_singleton_self _)
  constructor
  · exact augmented_side _ _ D.distinct ab bb D.shared.subset (by rwa [D.edgeCover,D.cover])
  · exact augmented_side _ _ D.distinct (mem_inter.mpr (mem_inter.mp ab).symm) (mem_inter.mpr (mem_inter.mp bb).symm)
      (by rw [inter_comm,D.shared]) (by rwa [union_comm D.right.edges, union_comm D.right.verts,D.edgeCover,D.cover])
end TwoSplit

theorem split_of_coloring {a b : V} (ab : a ≠ b) (c : V → Bool)
    (localc : ∀ e, (G e).1 ∉ ({a,b}:Finset V) → (G e).2 ∉ ({a,b}:Finset V) →
      c (G e).1 = c (G e).2)
    {x y : V} (hx : x ∉ ({a,b}:Finset V)) (hy : y ∉ ({a,b}:Finset V)) (diff : c x ≠ c y) :
    Nonempty (TwoSplit G) := by
  classical
  let D : Finset V := {a,b}
  let A := D ∪ univ.filter (fun z => c z = c x)
  let B := D ∪ univ.filter (fun z => c z ≠ c x)
  have aMem (w : V) : w ∈ A ↔ w ∈ D ∨ c w = c x := by simp [A]
  have bMem (w : V) : w ∈ B ↔ w ∈ D ∨ c w ≠ c x := by simp [B]
  let L : Finset E := univ.filter (fun e => (G e).1 ∈ A ∧ (G e).2 ∈ A)
  let P : Part G := ⟨L,A, fun e he => (mem_filter.mp he).2⟩
  let R : Part G := ⟨univ \ L,B,by
    intro e he
    have bad : ¬ ((G e).1 ∈ A ∧ (G e).2 ∈ A) := fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have step := localc e
    rw [aMem,aMem] at bad
    rw [bMem,bMem]
    change ((G e).1 ∉ D → (G e).2 ∉ D → c (G e).1 = c (G e).2) at step
    grind⟩
  refine ⟨⟨P,R,a,b,ab,?_,?_,?_,?_,?_,?_⟩⟩
  · ext z
    change z ∈ A ∩ B ↔ z ∈ D
    rw [mem_inter,aMem,bMem]
    tauto
  · ext z
    change z ∈ A ∪ B ↔ z ∈ univ
    rw [mem_union,aMem,bMem]
    simp only [mem_univ,iff_true]
    tauto
  · exact union_sdiff_of_subset (subset_univ _)
  · exact disjoint_left.mpr (fun _ h he => (mem_sdiff.mp he).2 h)
  · have miss : y ∉ A := fun h => (aMem y).mp h |>.elim hy (Ne.symm diff)
    change A.card < Fintype.card V
    rw [←card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr (fun eq => miss (eq ▸ mem_univ y)))
  · have miss : x ∉ B := fun h => (bMem x).mp h |>.elim hx (· rfl)
    change B.card < Fintype.card V
    rw [←card_univ]
    exact card_lt_card (ssubset_univ_iff.mpr (fun eq => miss (eq ▸ mem_univ x)))

theorem split_or_rigid (hg : BiconnectedOn G univ univ) (big : 3 < Fintype.card V) :
    Nonempty (TwoSplit G) ∨ VertexConnectivity (underlying G) 3 := by
  classical
  by_cases h : VertexConnectivity (underlying G) 3
  · exact Or.inr h
  left
  unfold VertexConnectivity at h
  push Not at h
  obtain ⟨r,hr,c,edges,x,hx,y,hy,ne⟩ := h big
  have same (e : E) (hl : (G e).1 ∉ r) (hr : (G e).2 ∉ r) : c (G e).1 = c (G e).2 := by
    by_cases eq : (G e).1 = (G e).2
    · rw [eq]
    · exact edges _ hl _ hr ⟨eq,e,Or.inl rfl⟩
  have contradiction (z : Option V) (cut : ∀ v, alive z v ↔ v ∉ r) : False := by
    apply ne
    exact (hg z).2 c (fun e _ hl hr => same e ((cut _).mp hl.2) ((cut _).mp hr.2))
      x ⟨mem_univ _,(cut _).mpr hx⟩ y ⟨mem_univ _,(cut _).mpr hy⟩
  have two : r.card = 2 := by
    by_contra neq
    have small : r.card ≤ 1 := by omega
    by_cases zero : r.card = 0
    · have eq := card_eq_zero.mp zero
      exact contradiction none (by simp [alive,eq])
    · obtain ⟨v,eq⟩ := card_eq_one.mp (show r.card = 1 by omega)
      exact contradiction (some v) (by simp [alive,eq])
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
  subst r
  exact split_of_coloring ab c same hx hy ne

end DistinctCycleLengths.Structure
