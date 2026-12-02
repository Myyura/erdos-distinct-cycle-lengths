module
public import DistinctCycleLengths.NetworkLiftCount
public import DistinctCycleLengths.RigidCount

/-! The rigid centroid estimate for actual network expansions, conditional
on the cited edge-removal and disjoint-edge inputs of the rigid count. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.RigidApex
open Finset TwoTrees
open scoped Classical

private theorem sum_pair_products {I : Type*} [DecidableEq I] (s : Finset I) (n : I → ℕ) :
    (∑ i ∈ s,n i)^2 = (∑ i ∈ s,(n i)^2) + 2*∑ t ∈ s.powersetCard 2,∏ i ∈ t,n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have dis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert x)) := by
      apply disjoint_left.mpr
      intro t ht hi
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      exact hx ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
    have extra : (∑ t ∈ (s.powersetCard 1).image (insert x),∏ i ∈ t,n i) = n x*(∑ i ∈ s,n i) := by
      rw [powersetCard_one,map_eq_image,image_image,sum_image]
      · rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        have ne : x ≠ j := fun h => hx (h ▸ hj)
        simp [ne]
      · intro j hj k hk eq
        have ne : x ≠ j := fun h => hx (h ▸ hj)
        have rev : x ≠ k := fun h => hx (h ▸ hk)
        have := congrArg (fun t : Finset I => t.erase x) eq
        simpa [Function.comp_def,ne,rev] using this
    rw [sum_insert hx,sum_insert hx,powersetCard_succ_insert hx 1,sum_union dis,extra]
    nlinarith

variable {I X : Type*} {B W : I → Type*} [DecidableEq X] [DecidableEq I] [∀ i,DecidableEq (W i)]
variable [Fintype I] [∀ i,Fintype (B i)]
variable (g : I → X × X) (N : (i : I) → B i → External (W i) × External (W i))

theorem expanded_pair_count (n : I → ℕ) (hp : ∀ i, n i+1 ≤ (terminalPaths N i).card) (a : ℕ)
    (ha : ∀ i j, i≠j → a ≤ (cyclePairs g i j).card) :
    a * (∑ t ∈ (univ : Finset I).powersetCard 2, ∏ i ∈ t,n i) ≤ (allCycles (expand g N)).card := by
  classical
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (count_variations g N n hp _)
  intro t ht
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp ((mem_powersetCard.mp ht).2)
  apply Nat.mul_le_mul_right
  convert ha i j ne using 1
  congr 1
  ext C
  simp [cyclePairs,allCycles,insert_subset_iff,singleton_subset_iff]

theorem centroid_bound (n : I → ℕ) (hp : ∀ i,n i+1 ≤ (terminalPaths N i).card)
    (a s b : ℕ) (pair : ∀ e f : I,e≠f → a ≤ (cyclePairs g e f).card)
    (raw : a*s^2 ≤ 4000*(allCycles g).card)
    (total : b=s+∑ i,n i) (half : ∀ i,2*n i ≤ b) :
    a*b^2 ≤ 64000*(allCycles (expand g N)).card := by
  classical
  let m := ∑ i,n i
  let p := ∑ t ∈ (univ : Finset I).powersetCard 2, ∏ i ∈ t,n i
  let q := (allCycles (expand g N)).card
  change a*b^2 ≤ 64000*q
  change b = s + m at total
  have lifts := count_skeleton g N (fun i => card_pos.mp (by have := hp i; omega))
  by_cases large : b ≤ 4*s
  · have hsq : b^2 ≤ (4*s)^2 := Nat.pow_le_pow_left large 2
    have h1 : a*s^2 ≤ 4000*q := raw.trans (Nat.mul_le_mul_left 4000 lifts)
    nlinarith [Nat.mul_le_mul_left a hsq]
  · have counted : a*p ≤ q := expanded_pair_count _ N n hp a pair
    have squares := sum_pair_products (univ : Finset I) n
    change m^2 = _+2*p at squares
    have cap : 2*(∑ i,(n i)^2) ≤ b*m := by
      rw [mul_sum,show m = ∑ i,n i from rfl,mul_sum]
      exact sum_le_sum (fun i _ => by nlinarith [Nat.mul_le_mul_right (n i) (half i)])
    have three : 3*b ≤ 4*m := by omega
    have bound : b^2 ≤ 16*p := by
      nlinarith [Nat.mul_le_mul_right b three,Nat.mul_le_mul_right m three]
    nlinarith [Nat.mul_le_mul_left a bound]

theorem centroid_apex (H : DeletionInputs) (F : Skeleton)
    {B W : F.Edge → Type*} [∀ i,Fintype (B i)] [∀ i, DecidableEq (W i)]
    (N : (i : F.Edge) → B i → External (W i) × External (W i))
    (n : F.Edge → ℕ) (hp : ∀ i,n i+1 ≤ (terminalPaths N i).card)
    (b : ℕ) (total : b = sizeRank F.graph + ∑ i,n i) (half : ∀ i,2*n i ≤ b) :
    apexNumber F.graph * b^2 ≤ 64000*(allCycles (expand (ends F.graph) N)).card := by
  obtain ⟨pair,_,raw⟩ := rigid_count H F
  exact centroid_bound (ends F.graph) N n hp _ _ b pair raw total half

end DistinctCycleLengths.RigidApex
