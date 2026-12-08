import Q4.Candidate.BinaryWordDivision

/-! Removing redundant high zero bits is a linear Boolean-list pass. This
module gives canonical output-length bounds for repeated word arithmetic. -/
namespace Q4.Candidate.BinaryWordArithmetic

theorem value_bits (n : ℕ) : value n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [value,bit,Nat.bit,ih,Nat.add_comm]

/-- Representation map, not charged as an arithmetic operation on an input. -/
def encodeInt (z : ℤ) : SignedWord := ⟨z.toNat.bits,(-z).toNat.bits⟩

theorem encodeInt_decode (z : ℤ) : (encodeInt z).decode=z := by
  simp only [encodeInt,SignedWord.decode,value_bits]
  omega

theorem encodeInt_width (z : ℤ) : (encodeInt z).width=z.natAbs.size := by
  cases z <;> simp [encodeInt,SignedWord.width,Nat.size_eq_bits_len]

def trim : Word → Run Word
  | [] => ⟨[],3⟩
  | b::bs =>
    let r := trim bs
    match b,r.result with
    | false,[] => ⟨[],r.steps+3⟩
    | _,_ => ⟨b::r.result,r.steps+3⟩

theorem trim_eq_bits (as : Word) : (trim as).result=(value as).bits := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    have hv : value (b::bs)=Nat.bit b (value bs) := by cases b <;> simp [value,bit,Nat.bit,Nat.add_comm]
    by_cases hz : value bs=0
    · cases b <;> simp [trim,ih,hz,value,bit]
    · have he := Nat.bits_append_bit (value bs) b (fun h => (hz h).elim)
      have hn : (value bs).bits≠[] := by
        intro h
        have hh := value_bits (value bs)
        rw [h] at hh
        exact hz hh.symm
      rw [hv,he]
      simp only [trim,ih]
      cases hbits : (value bs).bits with
      | nil => exact (hn hbits).elim
      | cons c cs => cases b <;> rfl

theorem trim_value (as : Word) : value (trim as).result=value as := by rw [trim_eq_bits,value_bits]

theorem trim_size (as : Word) : (trim as).result.length=(value as).size := by
  rw [trim_eq_bits,Nat.size_eq_bits_len]

theorem trim_length (as : Word) : (trim as).result.length≤as.length := by
  rw [trim_size]
  exact Nat.size_le.mpr (value_lt_pow_length as)

theorem trim_steps (as : Word) : (trim as).steps≤3*as.length+3 := by
  induction as with
  | nil => rfl
  | cons b bs ih =>
    simp only [trim]
    cases b <;> cases (trim bs).result <;> simp only [List.length_cons] at * <;> omega

def canonicalMultiply (as bs : Word) : Run Word :=
  let p := multiply as bs
  let t := trim p.result
  ⟨t.result,p.steps+t.steps+1⟩

theorem canonicalMultiply_value (as bs : Word) :
    value (canonicalMultiply as bs).result=value as*value bs := by
  simp only [canonicalMultiply,trim_value,multiply_value]

theorem canonicalMultiply_length (as bs : Word) :
    (canonicalMultiply as bs).result.length≤as.length+bs.length := by
  simp only [canonicalMultiply,trim_size,multiply_value]
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    value as*value bs ≤ value as*2^bs.length := Nat.mul_le_mul_left _ (value_lt_pow_length bs).le
    _ < 2^as.length*2^bs.length := Nat.mul_lt_mul_of_pos_right (value_lt_pow_length as) (by positivity)

theorem canonicalMultiply_steps (as bs : Word) :
    (canonicalMultiply as bs).steps≤50*(as.length+1)*(as.length+bs.length+1) := by
  have hm := multiply_steps as bs
  have hl := multiply_length as bs
  have ht := trim_steps (multiply as bs).result
  simp only [canonicalMultiply]
  nlinarith

#print axioms value_bits
#print axioms encodeInt_decode
#print axioms encodeInt_width
#print axioms trim_eq_bits
#print axioms trim_value
#print axioms trim_size
#print axioms trim_length
#print axioms trim_steps
#print axioms canonicalMultiply_value
#print axioms canonicalMultiply_length
#print axioms canonicalMultiply_steps

end Q4.Candidate.BinaryWordArithmetic
