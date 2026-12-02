module
public import DistinctCycleLengths.OpeningNetworkCriterion

/-! Children of a node have disjoint descendant sets. A local opening
therefore pays the charge of each original node at most once. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure.NetworkRecursion
open Finset NetworkBudget
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {ρ : Rooting V}
inductive Below (ρ : Rooting V) (x : V) : V→Prop where
  | self : Below ρ x x
  | next {z y} : Below ρ x z → ρ.parent y=some z → Below ρ x y

namespace Below
omit [Fintype V] [DecidableEq V] in
theorem trans {x y z : V} (h : Below ρ x y) (k : Below ρ y z) : Below ρ x z := by
  induction k with
  | self => exact h
  | next _ par ih => exact .next ih par

theorem depth (Q : RootedExpansion ρ) {a b : V} (h : Below ρ a b) : Q.depth a≤Q.depth b := by
  induction h with
  | self => rfl
  | next _ par ih => exact ih.trans (Q.descends _ _ par).le

omit [Fintype V] [DecidableEq V] in
theorem comparable {a b z : V} (h : Below ρ a z) (k : Below ρ b z) : Below ρ a b ∨ Below ρ b a := by
  induction h with
  | self => exact Or.inr k
  | next prior par ih =>
    cases k with
    | self => exact Or.inl (.next prior par)
    | next other eq =>
      have same := Option.some.inj (par.symm.trans eq)
      cases same
      exact ih other

omit [Fintype V] [DecidableEq V] in
theorem first {a z : V} (h : Below ρ a z) : z=a ∨ ∃i,ρ.parent i=some a ∧ Below ρ i z := by
  induction h with
  | self => exact Or.inl rfl
  | next _ par ih =>
    rcases ih with rfl|⟨i,hi,hz⟩
    · exact Or.inr ⟨_,par,.self⟩
    · exact Or.inr ⟨i,hi,.next hz par⟩

end Below

theorem same_child (Q : RootedExpansion ρ) {x i j z : V}
    (ip : i∈children ρ x) (jp : j∈children ρ x) (iz : Below ρ i z) (jz : Below ρ j z) : i=j := by
  have order {u v : V} (a : u∈children ρ x) (b : v∈children ρ x) (uv : Below ρ u v) : u=v := by
    cases uv with
    | self => rfl
    | next old par =>
      obtain rfl := Option.some.inj (par.symm.trans (mem_filter.mp b).2)
      have lo := old.depth Q
      have lt := Q.descends _ _ (mem_filter.mp a).2
      omega
  exact (iz.comparable jz).elim (order ip jp) (fun h => (order jp ip h).symm)

variable (Q : RootedExpansion ρ)
def below (x : V) := univ.filter (Below ρ x)
theorem below_split (x : V) : below (ρ:=ρ) x=insert x ((children ρ x).biUnion (below (ρ:=ρ))) := by
  ext z
  simp only [below,mem_filter,mem_univ,true_and,mem_insert,mem_biUnion,children]
  constructor
  · exact Below.first
  · rintro (rfl|⟨i,par,down⟩)
    · exact .self
    · exact (Below.next (.self) par).trans down

include Q in
theorem subtree_sum (w : V→ℕ) (x : V) : (∑ z∈below (ρ:=ρ) x,w z) =
    w x + ∑ i∈children ρ x,∑ z∈below (ρ:=ρ) i,w z := by
  have fresh : x ∉ (children ρ x).biUnion (below (ρ:=ρ)) := by
    intro hit
    obtain ⟨i,child,contains⟩ := mem_biUnion.mp hit
    have h := ((mem_filter.mp contains).2).depth Q
    have gt := Q.descends x i (mem_filter.mp child).2
    omega
  rw [below_split,sum_insert fresh,sum_biUnion]
  intro i hi j hj diff
  apply disjoint_left.mpr
  exact fun _ zi zj => diff (same_child Q hi hj (mem_filter.mp zi).2 (mem_filter.mp zj).2)

include Q in
theorem descendants_induction (P : V→Prop)
    (step : ∀x,(∀y,y∈children ρ x → P y) → P x) (x : V) : P x := by
  let max := (univ : Finset V).sup Q.depth
  have bound (z : V) : Q.depth z≤max := le_sup (f:=Q.depth) (mem_univ z)
  suffices all : ∀ k : ℕ,∀z,max-Q.depth z=k → P z by exact all _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z eq
    apply step z
    intro y hy
    have gt := Q.descends z y (mem_filter.mp hy).2
    exact ih _ (by have := bound y; omega) _ rfl

end DistinctCycleLengths.Structure.NetworkRecursion
end
