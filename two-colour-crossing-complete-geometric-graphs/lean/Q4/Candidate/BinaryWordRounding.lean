import Q4.Candidate.BinaryWordDivision

/-! Signed rational floor/ceiling from two binary long divisions. A signed
numerator is a difference of two words and the denominator is a positive word.
The executable functions never call native integer division or rational floor. -/
namespace Q4.Candidate.BinaryWordArithmetic

def bump (w : Word) (c : Bool) : Run Word :=
  if c then add w [true] else ⟨w,3⟩

theorem bump_value (w : Word) (c : Bool) : value (bump w c).result=value w+bit c := by
  cases c <;> simp [bump,add_value,value,bit]

theorem bump_length (w : Word) (c : Bool) : (bump w c).result.length≤w.length+2 := by
  cases c
  · simp [bump]
  · have h := add_length w [true]
    simpa [bump] using h.trans (show max w.length 1+1≤w.length+2 by omega)

theorem bump_steps (w : Word) (c : Bool) : (bump w c).steps≤10*w.length+13 := by
  cases c
  · simp [bump]
  · simpa [bump,Nat.mul_add] using add_steps w [true]

def roundDivide (x : SignedWord) (d : Word) : Run (SignedWord × SignedWord) :=
  let p := divide x.pos d
  let n := divide x.neg d
  let low := compare p.result.remainder n.result.remainder
  let high := compare n.result.remainder p.result.remainder
  let f := bump n.result.quotient low.result.1
  let c := bump p.result.quotient high.result.1
  ⟨(⟨p.result.quotient,f.result⟩,⟨c.result,n.result.quotient⟩),
    p.steps+n.steps+low.steps+high.steps+f.steps+c.steps+1⟩

theorem compare_less_bit (as bs : Word) :
    bit (compare as bs).result.1 = if value as<value bs then 1 else 0 := by
  simp only [bit,(compare_correct as bs).1]

/-- Arithmetic specification of the remainder comparison used by the code. -/
theorem difference_rounding (p n d qp qn rp rn : ℕ) (hd : 0<d)
    (hp : qp*d+rp=p) (hn : qn*d+rn=n) (hrp : rp<d) (hrn : rn<d) :
    ⌊((p:ℚ)-(n:ℚ))/(d:ℚ)⌋=(qp:ℤ)-(qn:ℤ)-(if rp<rn then 1 else 0) ∧
    ⌈((p:ℚ)-(n:ℚ))/(d:ℚ)⌉=(qp:ℤ)-(qn:ℤ)+(if rn<rp then 1 else 0) := by
  have hdQ : (0:ℚ)<d := by exact_mod_cast hd
  have hpQ : (qp:ℚ)*d+rp=p := by exact_mod_cast hp
  have hnQ : (qn:ℚ)*d+rn=n := by exact_mod_cast hn
  have hrpQ : (rp:ℚ)<d := by exact_mod_cast hrp
  have hrnQ : (rn:ℚ)<d := by exact_mod_cast hrn
  have hrp0 : (0:ℚ)≤rp := by positivity
  have hrn0 : (0:ℚ)≤rn := by positivity
  let r : ℚ := ((rp:ℚ)-(rn:ℚ))/(d:ℚ)
  have he : ((p:ℚ)-(n:ℚ))/(d:ℚ) = ((qp:ℚ)-(qn:ℚ))+r := by
    apply (div_eq_iff (ne_of_gt hdQ)).mpr
    dsimp [r]
    field_simp
    nlinarith
  have hlo : -1<r := (lt_div_iff₀ hdQ).mpr (by nlinarith)
  have hhi : r<1 := (div_lt_iff₀ hdQ).mpr (by nlinarith)
  rw [he]
  constructor
  · by_cases h : rp<rn
    · have hQ : (rp:ℚ)<rn := by exact_mod_cast h
      have hs : r<0 := div_neg_of_neg_of_pos (sub_neg.mpr hQ) hdQ
      apply Int.floor_eq_iff.mpr
      simp only [h,ite_true,Int.cast_sub,Int.cast_natCast,Int.cast_one]
      constructor <;> linarith
    · have hh : (rn:ℚ)≤rp := by exact_mod_cast (Nat.le_of_not_gt h)
      have hs : 0≤r := div_nonneg (by linarith) hdQ.le
      apply Int.floor_eq_iff.mpr
      simp only [h,ite_false,sub_zero,Int.cast_sub,Int.cast_natCast]
      constructor <;> linarith
  · by_cases h : rn<rp
    · have hQ : (rn:ℚ)<rp := by exact_mod_cast h
      have hs : 0<r := div_pos (sub_pos.mpr hQ) hdQ
      apply Int.ceil_eq_iff.mpr
      simp only [h,ite_true,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one]
      constructor <;> linarith
    · have hh : (rp:ℚ)≤rn := by exact_mod_cast (Nat.le_of_not_gt h)
      have hs : r≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdQ.le
      apply Int.ceil_eq_iff.mpr
      simp only [h,ite_false,add_zero,Int.cast_sub,Int.cast_natCast]
      constructor <;> linarith

theorem roundDivide_decode (x : SignedWord) (d : Word) (hd : 0<value d) :
    (roundDivide x d).result.1.decode=⌊(x.decode:ℚ)/(value d:ℚ)⌋ ∧
    (roundDivide x d).result.2.decode=⌈(x.decode:ℚ)/(value d:ℚ)⌉ := by
  have hp := divide_correct x.pos d hd
  have hn := divide_correct x.neg d hd
  have hh := difference_rounding (value x.pos) (value x.neg) (value d)
    (value (divide x.pos d).result.quotient) (value (divide x.neg d).result.quotient)
    (value (divide x.pos d).result.remainder) (value (divide x.neg d).result.remainder)
    hd hp.1 hn.1 hp.2 hn.2
  simp only [roundDivide,SignedWord.decode,bump_value,compare_less_bit,
    Nat.cast_add,Int.cast_sub,Int.cast_natCast]
  constructor
  · rw [hh.1]
    split_ifs <;> simp
    all_goals ring
  · rw [hh.2]
    split_ifs <;> simp
    all_goals ring

theorem roundDivide_width (x : SignedWord) (d : Word) :
    (roundDivide x d).result.1.width≤x.width+2 ∧
    (roundDivide x d).result.2.width≤x.width+2 := by
  have hp := (divide_lengths x.pos d).1
  have hn := (divide_lengths x.neg d).1
  have hf := bump_length (divide x.neg d).result.quotient
    (compare (divide x.pos d).result.remainder (divide x.neg d).result.remainder).result.1
  have hc := bump_length (divide x.pos d).result.quotient
    (compare (divide x.neg d).result.remainder (divide x.pos d).result.remainder).result.1
  simp only [roundDivide,SignedWord.width]
  constructor <;> omega

theorem roundDivide_steps (x : SignedWord) (d : Word) :
    (roundDivide x d).steps≤400*(x.width+d.length+1)^2 := by
  have hp := divide_steps x.pos d
  have hn := divide_steps x.neg d
  have lp := divide_lengths x.pos d
  have ln := divide_lengths x.neg d
  have hlo := compare_steps (divide x.pos d).result.remainder (divide x.neg d).result.remainder
  have hhi := compare_steps (divide x.neg d).result.remainder (divide x.pos d).result.remainder
  have hf := bump_steps (divide x.neg d).result.quotient
    (compare (divide x.pos d).result.remainder (divide x.neg d).result.remainder).result.1
  have hc := bump_steps (divide x.pos d).result.quotient
    (compare (divide x.neg d).result.remainder (divide x.pos d).result.remainder).result.1
  simp only [roundDivide,SignedWord.width]
  nlinarith [lp.1,lp.2,ln.1,ln.2]

#print axioms bump_value
#print axioms bump_length
#print axioms bump_steps
#print axioms compare_less_bit
#print axioms difference_rounding
#print axioms roundDivide_decode
#print axioms roundDivide_width
#print axioms roundDivide_steps

end Q4.Candidate.BinaryWordArithmetic
