module
public import DistinctCycleLengths.V2FixedBitArithmetic
public import Mathlib.Data.Nat.Bits

/-! The ripple-carry recurrence reads as ordinary addition at each bit
position, including its most significant carry. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice

private theorem carry_sum (a b c j : Nat) :
    bitValue (a ^^^ b ^^^ c) j + 2*bitValue (carryColumn a b c) j =
    bitValue a j+bitValue b j+bitValue c j := by
  simp only [bitValue,carryColumn,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> decide

private theorem head_tail (xs : List Nat) (j : Nat) :
    readColumns j xs = bitValue (xs.headD 0) j + 2*readColumns j xs.tail := by
  cases xs <;> simp [readColumns,bitValue]

theorem read_adc (n : Nat) (xs ys : List Nat) (c j : Nat) (lx : xs.length≤n) (ly : ys.length≤n) :
    readColumns j (adc n xs ys c) = readColumns j xs + readColumns j ys + bitValue c j := by
  induction n generalizing xs ys c with
  | zero =>
    have ex := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero lx)
    have ey := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ly)
    subst xs; subst ys
    by_cases zero : c=0 <;> simp [adc,zero,readColumns,bitValue]
  | succ n ih =>
    rw [adc,readColumns,ih _ _ _ (by simp only [List.length_tail]; omega)
      (by simp only [List.length_tail]; omega)]
    have xsEq := head_tail xs j
    have ysEq := head_tail ys j
    have sum := carry_sum (xs.headD 0) (ys.headD 0) c j
    omega

theorem read_addColumns (xs ys : List Nat) (j : Nat) :
    readColumns j (addColumns xs ys) = readColumns j xs + readColumns j ys := by
  rw [addColumns,read_adc _ _ _ _ _ (Nat.le_max_left _ _) (Nat.le_max_right _ _)]
  simp [bitValue]

theorem read_digitColumns (bits n w j : Nat) (hw : w<2^n) :
    readColumns j (digitColumns bits n w) = if bits.testBit j then w else 0 := by
  induction n generalizing w with
  | zero =>
    have ex : w=0 := by simpa using hw
    simp [digitColumns,readColumns,ex]
  | succ n ih =>
    have bound : w/2<2^n := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa [Nat.pow_succ] using hw)
    rw [digitColumns,readColumns,ih _ bound]
    have modle := Nat.mod_lt w (by decide : 0<2)
    have sum := Nat.mod_add_div w 2
    by_cases eq : w%2=1 <;> cases bit : bits.testBit j <;> simp [eq,bitValue,bit] <;> omega

theorem read_weighted (width : Nat) (es : List (Nat × Nat)) (j : Nat)
    (ok : ∀ e∈es,e.2<2^width) :
    readColumns j (weighted width es) = (es.map (fun e => if e.1.testBit j then e.2 else 0)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨c,w⟩ := e
    rw [weighted,read_addColumns,read_digitColumns _ _ _ _ (ok _ List.mem_cons_self),
      ih (fun e he => ok e (List.mem_cons_of_mem _ he))]
    rfl

theorem matching_bit (xs : List Nat) (w mask j : Nat) :
    (matchingBits xs w mask).testBit j = true ↔ mask.testBit j=true ∧ readColumns j xs=w := by
  induction xs generalizing w mask with
  | nil =>
    by_cases z : w=0
    · subst w; simp [matchingBits,readColumns]
    · have hz : 0 ≠ w := Ne.symm z
      simp [matchingBits,readColumns,z,hz]
  | cons x xs ih =>
    rw [matchingBits,readColumns]
    by_cases z : mask=0
    · simp [z]
    rw [ite_eq_right z]
    have modlt := Nat.mod_lt w (by decide : 0<2)
    have sum := Nat.mod_add_div w 2
    by_cases e : w%2=1 <;> simp only [e,ite_true,ite_false,ih,Nat.testBit_and,Nat.testBit_xor,bitValue]
      <;> cases mask.testBit j <;> cases x.testBit j <;> simp <;> omega

end DistinctCycleLengths.FixedBitSlice
