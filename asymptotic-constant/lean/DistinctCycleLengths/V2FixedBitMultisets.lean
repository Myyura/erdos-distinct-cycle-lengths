module
public import DistinctCycleLengths.V2FixedBitCounts
public import DistinctCycleLengths.V2FixedBitCatalogue
public import DistinctCycleLengths.V2K14FixedCountPairs
public import Mathlib.Data.List.Perm.Subperm

/-! Counts at the listed endpoint pairs, together with total mass,
certify the full multiset, including endpoint pairs that could in
principle have been omitted by the generator. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open Finset V2K14.Ledger V2K14.Ledger.FixedProfile.Affine

theorem live_count (n : Nat) (p : Nat→Bool) {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (f : Nat→α) (a : α) :
    (((List.range n).filter p).map f).count a =
      ∑j∈range n,if p j=true ∧ f j=a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.map_append,List.count_append,sum_range_succ,ih]
    by_cases hp : p n
    · by_cases eq : f n=a <;> simp [hp,eq]
    · simp [Bool.eq_false_of_not_eq_true hp]

theorem live_length (rank t : Nat) : (livePositions rank t).length = countTape rank t := by
  rw [count_eq,livePositions]
  have eq (n : Nat) : ((List.range n).filter t.testBit).length = ∑j∈range n,bitValue t j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.filter_append,List.length_append,sum_range_succ,ih]
      cases h : t.testBit n <;> simp [h,bitValue]
  exact eq _

theorem checked_counts {α : Type} [BEq α] [LawfulBEq α] (left right : List α)
    (total : left.length=right.length)
    (h : ∀ k∈right,right.count k≤left.count k) : left.Perm right :=
  ((List.subperm_ext_iff.mpr h).perm_of_length_le total.le).symm

theorem length_groups (groups : List SlotGroup) :
    (groups.flatMap expandGroup).length = (groups.map SlotGroup.copies).sum := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons,List.length_append,expandGroup,List.length_replicate,
      ih,List.map_cons,List.sum_cons]

theorem orderedPair_iff (p : Nat × Nat) (a b : Nat) (order : a≤b) :
    orderedPair p=(a,b) ↔ p=(a,b) ∨ p=(b,a) := by
  obtain ⟨x,y⟩ := p
  by_cases h : x≤y
  · simp only [orderedPair,min_eq_left h,max_eq_right h,Prod.mk.injEq]
    omega
  · have le := (Nat.lt_of_not_ge h).le
    simp only [orderedPair,min_eq_right le,max_eq_left le,Prod.mk.injEq]
    omega

end DistinctCycleLengths.FixedBitSlice
