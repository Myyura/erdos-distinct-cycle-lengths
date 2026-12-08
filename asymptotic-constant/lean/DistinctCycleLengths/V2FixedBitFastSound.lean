module
public import DistinctCycleLengths.V2FixedBitFast
public import DistinctCycleLengths.V2FixedBitCounts

/-! The byte table is checked at all 256 inputs. The proof of the
full counter follows the same positional bisection as the cardinality
formula for the original bit tape. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open Finset

private theorem byte_verified : ∀ u : Fin 256, byteCount u.val=countTape 3 u.val := by decide +kernel

theorem byte_count (x : Nat) : byteCount x=countTape 3 x := by
  let u : Fin 256 := ⟨x%256,Nat.mod_lt _ (by decide)⟩
  have step := byte_verified u
  change byteCount (x%256)=countTape 3 (x%256) at step
  simp only [byteCount,Nat.mod_mod] at step ⊢
  rw [step,count_eq,count_eq]
  apply sum_congr rfl
  intro k hk
  change bitValue (x%2^8) k=bitValue x k
  have h := Nat.testBit_mod_two_pow x 8 k
  have small : k<8 := mem_range.mp hk
  unfold bitValue
  rw [h]
  simp [small]

theorem count_bytes (n x : Nat) : countBytes n x = countTape (n+3) x := by
  induction n generalizing x with
  | zero => exact byte_count x
  | succ n ih =>
    change (if x=0 then 0 else _) = countTape ((n+3)+1) x
    rw [countTape]
    split <;> simp [ih]

theorem fast_count (k x : Nat) : fastCount k x=countTape k x := by
  rw [fastCount]
  split
  · rfl
  · rw [count_bytes]
    congr 1
    omega

theorem fast_occurrences (k b : Nat) (cs : List Nat) (t a z : Nat) :
    fastOccurrences k b cs t a z=occurrences k b cs t a z := by
  simp [fastOccurrences,occurrences,fast_count]

end DistinctCycleLengths.FixedBitSlice
