module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! The three terminal-path budgets for a rooted SPQR network. Its local
path and rank data distinguish series, parallel, and rigid skeletons; the
integer C is the reciprocal constant of the rigid marked-edge estimate. -/
@[expose] public section
namespace DistinctCycleLengths.NetworkBudget
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped Classical

inductive Kind | edge | series | parallel | rigid deriving DecidableEq

/-- A child's parent is unique and precisely the root has no parent. -/
structure Rooting (V : Type*) where
  root : V
  parent : V → Option V
  root_only : ∀ x, parent x = none ↔ x=root

def children (ρ : Rooting V) (x : V) := univ.filter fun y => ρ.parent y = some x

theorem telescope (ρ : Rooting V) (w : V → ℕ) :
    (∑ x, ∑ y ∈ children ρ x, w y) + w ρ.root = ∑ x, w x := by
  classical
  have hp (y : V) : ∑ x : V, (if ρ.parent y = some x then w y else 0) =
      if y=ρ.root then 0 else w y := by
    cases h : ρ.parent y with
    | none => simp [(ρ.root_only y).mp h]
    | some p =>
      have ne : y ≠ ρ.root := fun z => by have hn := (ρ.root_only y).mpr z; rw [h] at hn; contradiction
      simp [ne]
  simp only [children,sum_filter]
  rw [sum_comm]
  simp_rw [hp]
  rw [← sum_erase_add (s := univ) w (mem_univ ρ.root)]
  simp only [Nat.add_right_cancel_iff]
  have eq (x : V) : (if x = ρ.root then 0 else w x) = (if x ≠ ρ.root then w x else 0) := by by_cases h : x=ρ.root <;> simp [h]
  simp_rw [eq]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext; simp

variable {V₁ : Type*} [DecidableEq V₁]

theorem series_product (s : Finset V₁) (w : V₁ → ℕ) :
    1 + ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1+w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have up := Nat.mul_le_mul_left (1+w a) ih
    apply le_trans _ up
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega

def Branches (s : Finset V₁) (w : V₁ → ℕ) :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ 0 < w x ∧ 0 < w y

theorem series_branch (s : Finset V₁) (w : V₁ → ℕ) (h : Branches s w) :
    2 + 3*∑ i ∈ s,w i ≤ 2 * ∏ i ∈ s,(1+w i) := by
  rcases h with ⟨x,hx,y,hy,ne,px,py⟩
  have rest := series_product (s.erase x) w
  have yr := single_le_sum (s := s.erase x) (f := w) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨ne.symm,hy⟩)
  have total := sum_erase_add s w hx
  have pr := prod_erase_mul (s := s) (fun i => 1+w i) hx
  have hi := Nat.mul_le_mul_right (1+w x) rest
  have rpos : 0 < ∑ i ∈ s.erase x, w i := py.trans_le yr
  have wx : w x ≤ w x * (∑ i ∈ s.erase x, w i) := Nat.le_mul_of_pos_right _ rpos
  have wy : (∑ i ∈ s.erase x,w i) ≤ w x * (∑ i ∈ s.erase x,w i) := Nat.le_mul_of_pos_left _ px
  nlinarith only [total,pr,hi,wx,wy]

/-- `w x + 1` is the number of terminal paths, and `b x` is the
cycle rank. On rigid nodes `t` counts cycles through the parent edge
and `pair` counts cycles using it and the child edge. -/
structure Data (ρ : Rooting V) where
  kind : V → Kind
  w : V → ℕ
  b : V → ℕ
  s : V → ℕ
  a : V → ℕ
  t : V → ℕ
  pair : V → V → ℕ
  disj : V → V → Prop
  child_rank : ∀ i, b i ≤ w i
  leaf : ∀ x, kind x = .edge → children ρ x = ∅
  parallel : ∀ x, kind x = .parallel → (∑ i ∈ children ρ x,(w i+1)) ≤ w x+1
  series : ∀ x, kind x = .series → (∏ i ∈ children ρ x,(1+w i)) ≤ w x+1
  series_rank : ∀ x, kind x = .series → b x ≤ ∑ i ∈ children ρ x,b i
  rigid_rank : ∀ x, kind x = .rigid → b x + 1 ≤ s x + ∑ i ∈ children ρ x,b i
  rigid_paths : ∀ x, kind x = .rigid → t x+∑ i ∈ children ρ x,pair x i*w i ≤ w x+1

/-- Only rigid-cycle estimates enter these three inequalities. -/
structure RigidEstimates (ρ : Rooting V) (D : Data ρ) (C : ℕ) : Prop where
  apex : ∀ x, D.kind x = .rigid → 1 ≤ D.a x
  count : ∀ x, D.kind x = .rigid → D.a x * D.s x ≤ C*D.t x
  marked : ∀ x, D.kind x = .rigid → 2 ≤ D.t x
  common : ∀ x, D.kind x = .rigid → ∀ i ∈ children ρ x, 2 ≤ D.pair x i
  disjoint : ∀ x, D.kind x = .rigid → ∀ i ∈ children ρ x, D.disj x i → D.s x-1 ≤ D.pair x i

def increment (ρ : Rooting V) (D : Data ρ) (x : V) := D.w x - ∑ i ∈ children ρ x,D.w i
def charged (ρ : Rooting V) (D : Data ρ) (x : V) :=
  D.kind x = .rigid ∨ D.kind x = .series ∧ Branches (children ρ x) D.w

private theorem rigid_increment (ρ : Rooting V) (D : Data ρ) {C : ℕ} (R : RigidEstimates ρ D C)
    {x} (hx : D.kind x = .rigid) :
    D.t x + ∑ i ∈ children ρ x, D.w i +
      ∑ i ∈ children ρ x, (D.pair x i-1)*D.w i ≤ D.w x+1 := by
  have eq : ∑ i ∈ children ρ x, D.pair x i*D.w i =
      (∑ i ∈ children ρ x,D.w i)+∑ i ∈ children ρ x,(D.pair x i-1)*D.w i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i hi
    have h := R.common x hx i hi
    rw [← one_add_mul, Nat.add_sub_of_le (by omega : 1 ≤ D.pair x i)]
  have hs := D.rigid_paths x hx
  rw [eq] at hs; omega

theorem increment_add (ρ : Rooting V) (D : Data ρ) {C : ℕ} (R : RigidEstimates ρ D C) (x : V) :
    increment ρ D x + ∑ i ∈ children ρ x,D.w i = D.w x := by
  apply Nat.sub_add_cancel
  cases hk : D.kind x with
  | edge => simp [D.leaf x hk]
  | parallel =>
    have hp := D.parallel x hk
    rw [sum_add_distrib] at hp
    by_cases emp : children ρ x = ∅
    · simp [emp]
    · have h := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
      simp at hp; omega
  | series =>
    have h := series_product (children ρ x) D.w
    have bound := h.trans (D.series x hk); omega
  | rigid =>
    have h := rigid_increment ρ D R hk
    have h2 := R.marked x hk; omega

private theorem rigid_quota (ρ : Rooting V) (D : Data ρ) {C : ℕ} (R : RigidEstimates ρ D C)
    {x} (hx : D.kind x = .rigid) :
    D.b x ≤ (2*C+1)*increment ρ D x ∧ D.a x*D.s x ≤ (2*C)*increment ρ D x ∧
      (∑ i ∈ (children ρ x).filter (D.disj x), (D.s x-2)*D.w i) ≤ increment ρ D x := by
  have budget := rigid_increment ρ D R hx
  have inc := increment_add ρ D R x
  have mark := R.marked x hx
  have lim : D.t x ≤ 2*increment ρ D x := by omega
  have a := (R.count x hx).trans (Nat.mul_le_mul_left C lim)
  have a' : D.a x*D.s x ≤ (2*C)*increment ρ D x := by nlinarith only [a]
  have s := (Nat.le_mul_of_pos_left (D.s x) (R.apex x hx)).trans a'
  have comb : ∑ i ∈ children ρ x,D.w i ≤ ∑ i ∈ children ρ x,(D.pair x i-1)*D.w i :=
    sum_le_sum (fun i hi => Nat.le_mul_of_pos_left _ (by have := R.common x hx i hi; omega))
  have rank := D.rigid_rank x hx
  have child := sum_le_sum (s := children ρ x) (fun i _ => D.child_rank i)
  refine ⟨by nlinarith only [budget,inc,mark,s,comb,rank,child],a',?_⟩
  calc _ ≤ ∑ i ∈ (children ρ x).filter (D.disj x),(D.pair x i-1)*D.w i := by
         apply sum_le_sum; intro i hi
         exact Nat.mul_le_mul_right _ (by have := R.disjoint x hx i (mem_filter.mp hi).1 (mem_filter.mp hi).2; omega)
       _ ≤ ∑ i ∈ children ρ x,(D.pair x i-1)*D.w i := sum_le_sum_of_subset (filter_subset ..)
       _ ≤ _ := by omega

theorem terminal_path_budgets (ρ : Rooting V) (D : Data ρ) {C : ℕ} (R : RigidEstimates ρ D C) :
    (∑ x : V with charged ρ D x,D.b x) ≤ (2*C+2)*D.w ρ.root ∧
    (∑ x : V with D.kind x = .rigid, D.a x*D.s x) ≤ (2*C)*D.w ρ.root ∧
    (∑ x : V with D.kind x = .rigid,
      ∑ i ∈ (children ρ x).filter (D.disj x),(D.s x-2)*D.w i) ≤ D.w ρ.root := by
  classical
  have local_sum := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => increment_add ρ D R x)
  rw [sum_add_distrib] at local_sum
  have root := telescope ρ D.w
  change (∑ x, increment ρ D x) + (∑ x, ∑ i ∈ children ρ x, D.w i) = ∑ x, D.w x at local_sum
  change (∑ x, ∑ i ∈ children ρ x, D.w i) + D.w ρ.root = ∑ x, D.w x at root
  have allsum : (∑ x, increment ρ D x) = D.w ρ.root := by omega
  have branch (x : V) (hs : D.kind x = .series) (h : Branches (children ρ x) D.w) :
      D.b x ≤ 2*increment ρ D x := by
    have hc := series_branch (children ρ x) D.w h
    have top := Nat.mul_le_mul_left 2 (D.series x hs)
    have inc := increment_add ρ D R x
    have child := sum_le_sum (s := children ρ x) (fun i _ => D.child_rank i)
    have rank := D.series_rank x hs; omega
  constructor
  · rw [← allsum, mul_sum,sum_filter]
    apply sum_le_sum; intro x _
    by_cases h : charged ρ D x
    · simp only [h,ite_true]
      rcases h with h|⟨hs,hb⟩
      · exact (rigid_quota ρ D R h).1.trans (Nat.mul_le_mul_right _ (by omega))
      · exact (branch x hs hb).trans (Nat.mul_le_mul_right _ (by omega))
    · simp [h]
  constructor
  · rw [← allsum,mul_sum,sum_filter]
    apply sum_le_sum; intro x _
    by_cases h : D.kind x = .rigid <;> simp [h,(rigid_quota ρ D R)]
  · rw [← allsum,sum_filter]
    apply sum_le_sum; intro x _
    by_cases h : D.kind x = .rigid <;> simp [h,(rigid_quota ρ D R)]

end DistinctCycleLengths.NetworkBudget
