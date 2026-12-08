module
public import DistinctCycleLengths.V2FixedBitSums
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Count labelled word positions in a bit column by bisecting its
index range. This also handles reversed affine endpoints. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open Finset

theorem count_eq (k x : Nat) :
    countTape k x = ∑ j ∈ range (2^k), bitValue x j := by
  induction k generalizing x with
  | zero => simp [countTape]
  | succ k ih =>
    by_cases z : x=0
    · simp [countTape,z,bitValue]
    rw [countTape,ite_eq_right z]
    dsimp only
    rw [ih,ih,Nat.pow_succ,Nat.mul_two,Finset.sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro j hj
      simp [bitValue,Nat.testBit_mod_two_pow,mem_range.mp hj]
    · apply sum_congr rfl
      intro j _
      simp [bitValue,Nat.testBit_shiftRight,Nat.add_comm]

theorem occurrences_eq (k base : Nat) (cols : List Nat) (tape a b : Nat) :
    occurrences k base cols tape a b = ∑ j∈range (2^k),
      if tape.testBit j = true ∧ (readColumns j cols=a+base*b ∨ readColumns j cols=b+base*a)
        then 1 else 0 := by
  rw [occurrences,count_eq]
  refine sum_congr rfl fun j _ => ?_
  unfold bitValue
  congr 1
  apply propext
  simp only [Nat.testBit_or,Bool.or_eq_true,matching_bit]
  by_cases eq : a=b
  · subst b; simp
  · rw [ite_eq_right eq,matching_bit]
    tauto

end DistinctCycleLengths.FixedBitSlice
