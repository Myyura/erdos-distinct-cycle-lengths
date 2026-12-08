import Q4.Candidate.BinaryWordCanonical
import Q4.Candidate.BinaryWordRounding

/-! Unreduced rational arithmetic with canonical binary magnitudes. The
positive denominator is retained explicitly. No gcd or native rational
arithmetic occurs in any executable operation. -/
namespace Q4.Candidate.BinaryWordArithmetic

structure Magnitude where
  negative : Bool
  digits : Word
  deriving Repr

def Magnitude.decode (x : Magnitude) : ℤ := if x.negative then -(value x.digits:ℤ) else value x.digits

def signedMagnitude (negative : Bool) (digits : Word) : SignedWord :=
  if negative then ⟨[],digits⟩ else ⟨digits,[]⟩

theorem signedMagnitude_decode (negative : Bool) (digits : Word) :
    (signedMagnitude negative digits).decode = if negative then -(value digits:ℤ) else value digits := by
  cases negative <;> simp [signedMagnitude,SignedWord.decode,value]

def normalizeSigned (x : SignedWord) : Run Magnitude :=
  let c := compare x.pos x.neg
  if c.result.1 then
    let s := subtract x.neg x.pos
    let t := trim s.result
    ⟨⟨true,t.result⟩,c.steps+s.steps+t.steps+1⟩
  else
    let s := subtract x.pos x.neg
    let t := trim s.result
    ⟨⟨false,t.result⟩,c.steps+s.steps+t.steps+1⟩

theorem normalizeSigned_decode (x : SignedWord) :
    (normalizeSigned x).result.decode=x.decode := by
  have hc := compare_correct x.pos x.neg
  simp only [normalizeSigned]
  split_ifs with h
  · have hs := subtract_value x.neg x.pos (hc.1.mp h).le
    simp only [Magnitude.decode,trim_value,ite_true,SignedWord.decode]
    omega
  · have hge : value x.neg≤value x.pos := by
      have hn : ¬value x.pos<value x.neg := fun hlt => h (hc.1.mpr hlt)
      omega
    have hs := subtract_value x.pos x.neg hge
    simp only [Magnitude.decode,trim_value,Bool.false_eq_true,ite_false,SignedWord.decode]
    omega

theorem normalizeSigned_length (x : SignedWord) :
    (normalizeSigned x).result.digits.length≤max x.pos.length x.neg.length := by
  have hp := trim_length (subtract x.pos x.neg).result
  have hn := trim_length (subtract x.neg x.pos).result
  rw [subtract_length] at hp hn
  simp only [normalizeSigned]
  split_ifs <;> simp only <;> omega

theorem normalizeSigned_steps (x : SignedWord) :
    (normalizeSigned x).steps≤30*x.width+10 := by
  have hc := compare_steps x.pos x.neg
  have hp := subtract_steps x.pos x.neg
  have hn := subtract_steps x.neg x.pos
  have htp := trim_steps (subtract x.pos x.neg).result
  have htn := trim_steps (subtract x.neg x.pos).result
  rw [subtract_length] at htp htn
  simp only [normalizeSigned,SignedWord.width]
  split_ifs <;> simp only <;> omega

structure RawRat where
  negative : Bool
  numerator : Word
  denominator : Word
  deriving Repr

def RawRat.num (x : RawRat) : ℤ := if x.negative then -(value x.numerator:ℤ) else value x.numerator

def RawRat.decode (x : RawRat) : ℚ := (x.num:ℚ)/(value x.denominator:ℚ)
def RawRat.Valid (x : RawRat) : Prop := 0<value x.denominator
def RawRat.width (x : RawRat) : ℕ := max x.numerator.length x.denominator.length

def rawZero : RawRat := ⟨false,[],[true]⟩
def rawOne : RawRat := ⟨false,[true],[true]⟩
def rawNeg (x : RawRat) : RawRat := ⟨!x.negative,x.numerator,x.denominator⟩

theorem rawNeg_decode (x : RawRat) : (rawNeg x).decode= -x.decode := by
  cases hx : x.negative <;> simp [rawNeg,RawRat.decode,RawRat.num,hx] <;> ring

def rawSub (x y : RawRat) : Run RawRat :=
  let a := canonicalMultiply x.numerator y.denominator
  let b := canonicalMultiply y.numerator x.denominator
  let d := canonicalMultiply x.denominator y.denominator
  let s := signedSub (signedMagnitude x.negative a.result) (signedMagnitude y.negative b.result)
  let n := normalizeSigned s.result
  ⟨⟨n.result.negative,n.result.digits,d.result⟩,a.steps+b.steps+d.steps+s.steps+n.steps+1⟩

def rawMul (x y : RawRat) : Run RawRat :=
  let n := canonicalMultiply x.numerator y.numerator
  let d := canonicalMultiply x.denominator y.denominator
  ⟨⟨x.negative ^^ y.negative,n.result,d.result⟩,n.steps+d.steps+1⟩

def rawDiv (x y : RawRat) : Run RawRat :=
  let c := compare y.numerator []
  if c.result.2 then ⟨rawZero,c.steps+1⟩ else
    let n := canonicalMultiply x.numerator y.denominator
    let d := canonicalMultiply x.denominator y.numerator
    ⟨⟨x.negative ^^ y.negative,n.result,d.result⟩,c.steps+n.steps+d.steps+1⟩

def rawAdd (x y : RawRat) : Run RawRat := rawSub x (rawNeg y)

theorem rawSub_num (x y : RawRat) :
    (rawSub x y).result.num=x.num*(value y.denominator:ℤ)-y.num*(value x.denominator:ℤ) := by
  have hn := normalizeSigned_decode ((signedSub
    (signedMagnitude x.negative (canonicalMultiply x.numerator y.denominator).result)
    (signedMagnitude y.negative (canonicalMultiply y.numerator x.denominator).result)).result)
  change _= _ at hn
  simp only [signedSub_decode,signedMagnitude_decode,canonicalMultiply_value,Nat.cast_mul] at hn
  change (normalizeSigned _).result.decode= _
  rw [hn]
  cases hx : x.negative <;> cases hy : y.negative <;> simp [RawRat.num,hx,hy]

theorem rawSub_decode (x y : RawRat) (hx : x.Valid) (hy : y.Valid) :
    (rawSub x y).result.decode=x.decode-y.decode := by
  have hdx : (value x.denominator:ℚ)≠0 := by exact_mod_cast (ne_of_gt hx)
  have hdy : (value y.denominator:ℚ)≠0 := by exact_mod_cast (ne_of_gt hy)
  simp only [RawRat.decode,rawSub_num,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  change _ / ((value (canonicalMultiply x.denominator y.denominator).result:ℕ):ℚ)=_
  rw [canonicalMultiply_value,Nat.cast_mul]
  field_simp

theorem rawSub_valid (x y : RawRat) (hx : x.Valid) (hy : y.Valid) : (rawSub x y).result.Valid := by
  simpa only [rawSub,RawRat.Valid,canonicalMultiply_value] using Nat.mul_pos hx hy

theorem rawMul_decode (x y : RawRat) : (rawMul x y).result.decode=x.decode*y.decode := by
  cases hx : x.negative <;> cases hy : y.negative <;>
    simp [rawMul,RawRat.decode,RawRat.num,canonicalMultiply_value,hx,hy,Nat.cast_mul,div_mul_div_comm]

theorem rawMul_valid (x y : RawRat) (hx : x.Valid) (hy : y.Valid) : (rawMul x y).result.Valid := by
  simpa only [rawMul,RawRat.Valid,canonicalMultiply_value] using Nat.mul_pos hx hy

theorem rawDiv_decode (x y : RawRat) : (rawDiv x y).result.decode=x.decode/y.decode := by
  have hc := (compare_correct y.numerator []).2
  simp only [value] at hc
  simp only [rawDiv]
  split_ifs with h
  · have hy0 := hc.mp h
    cases hy : y.negative <;> simp [rawZero,RawRat.decode,RawRat.num,value,bit,hy,hy0]
  · cases hx : x.negative <;> cases hy : y.negative <;>
      simp [RawRat.decode,RawRat.num,canonicalMultiply_value,hx,hy,Nat.cast_mul,div_div_eq_mul_div]
      <;> ring

theorem rawDiv_valid (x y : RawRat) (hx : x.Valid) : (rawDiv x y).result.Valid := by
  have hc := (compare_correct y.numerator []).2
  simp only [value] at hc
  simp only [rawDiv]
  split_ifs with h
  · simp [rawZero,RawRat.Valid,value,bit]
  · have hn : 0<value y.numerator := by
      have hz : value y.numerator≠0 := fun he => h (hc.mpr he)
      omega
    simpa only [RawRat.Valid,canonicalMultiply_value] using Nat.mul_pos hx hn

theorem rawAdd_decode (x y : RawRat) (hx : x.Valid) (hy : y.Valid) :
    (rawAdd x y).result.decode=x.decode+y.decode := by
  rw [rawAdd,rawSub_decode x (rawNeg y) hx hy,rawNeg_decode]
  ring

theorem signedMagnitude_length (s : Bool) (w : Word) :
    (signedMagnitude s w).pos.length≤w.length ∧ (signedMagnitude s w).neg.length≤w.length := by
  cases s <;> simp [signedMagnitude]

theorem signedMagnitude_width (s : Bool) (w : Word) : (signedMagnitude s w).width=w.length := by
  cases s <;> simp [signedMagnitude,SignedWord.width]

theorem signedSub_component_bound (x y : SignedWord) (L M : ℕ)
    (hx : x.pos.length≤L ∧ x.neg.length≤L) (hy : y.pos.length≤M ∧ y.neg.length≤M) :
    (signedSub x y).result.pos.length≤max L M+1 ∧
    (signedSub x y).result.neg.length≤max L M+1 := by
  have hp := add_length x.pos y.neg
  have hn := add_length x.neg y.pos
  simp only [signedSub]
  constructor <;> omega

theorem rawSub_width (x y : RawRat) : (rawSub x y).result.width≤x.width+y.width+1 := by
  have ha := canonicalMultiply_length x.numerator y.denominator
  have hb := canonicalMultiply_length y.numerator x.denominator
  have hd := canonicalMultiply_length x.denominator y.denominator
  have hs := signedSub_component_bound
    (signedMagnitude x.negative (canonicalMultiply x.numerator y.denominator).result)
    (signedMagnitude y.negative (canonicalMultiply y.numerator x.denominator).result)
    _ _ (signedMagnitude_length _ _) (signedMagnitude_length _ _)
  have hn := normalizeSigned_length ((signedSub
    (signedMagnitude x.negative (canonicalMultiply x.numerator y.denominator).result)
    (signedMagnitude y.negative (canonicalMultiply y.numerator x.denominator).result)).result)
  simp only [rawSub,RawRat.width]
  omega

theorem rawMul_width (x y : RawRat) : (rawMul x y).result.width≤x.width+y.width := by
  have hn := canonicalMultiply_length x.numerator y.numerator
  have hd := canonicalMultiply_length x.denominator y.denominator
  simp only [rawMul,RawRat.width]
  omega

theorem rawDiv_width (x y : RawRat) (hx : 1≤x.width) :
    (rawDiv x y).result.width≤x.width+y.width := by
  have hn := canonicalMultiply_length x.numerator y.denominator
  have hd := canonicalMultiply_length x.denominator y.numerator
  simp only [rawDiv]
  split_ifs
  · simpa [rawZero,RawRat.width] using (show 1≤x.width+y.width by omega)
  · simp only [RawRat.width]
    omega

theorem RawRat.component_le (x : RawRat) :
    x.numerator.length≤x.width ∧ x.denominator.length≤x.width := by simp [RawRat.width]

theorem RawRat.one_le_width (x : RawRat) (hx : x.Valid) : 1≤x.width := by
  have hh := x.component_le.2
  cases he : x.denominator with
  | nil => simp only [RawRat.Valid,he,value] at hx; omega
  | cons b bs => simp only [he,List.length_cons] at hh; omega

theorem canonicalMultiply_steps_uniform (as bs : Word) (L M : ℕ)
    (ha : as.length≤L) (hb : bs.length≤M) :
    (canonicalMultiply as bs).steps≤50*(L+M+1)^2 := by
  have h1 : as.length+1≤L+M+1 := by omega
  have h2 : as.length+bs.length+1≤L+M+1 := by omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 50 h1) h2
  simpa only [pow_two,Nat.mul_assoc] using (canonicalMultiply_steps as bs).trans hh

theorem rawSub_steps (x y : RawRat) :
    (rawSub x y).steps≤500*(x.width+y.width+1)^2 := by
  have xa := x.component_le
  have ya := y.component_le
  have ha := canonicalMultiply_steps_uniform x.numerator y.denominator x.width y.width xa.1 ya.2
  have hb := canonicalMultiply_steps_uniform y.numerator x.denominator y.width x.width ya.1 xa.2
  have hd := canonicalMultiply_steps_uniform x.denominator y.denominator x.width y.width xa.2 ya.2
  have la := canonicalMultiply_length x.numerator y.denominator
  have lb := canonicalMultiply_length y.numerator x.denominator
  have hs := signedSub_steps (signedMagnitude x.negative (canonicalMultiply x.numerator y.denominator).result)
    (signedMagnitude y.negative (canonicalMultiply y.numerator x.denominator).result)
  have ls := signedSub_width (signedMagnitude x.negative (canonicalMultiply x.numerator y.denominator).result)
    (signedMagnitude y.negative (canonicalMultiply y.numerator x.denominator).result)
  have hn := normalizeSigned_steps (signedSub
    (signedMagnitude x.negative (canonicalMultiply x.numerator y.denominator).result)
    (signedMagnitude y.negative (canonicalMultiply y.numerator x.denominator).result)).result
  simp only [signedMagnitude_width] at hs ls
  simp only [rawSub]
  nlinarith [Nat.zero_le x.width,Nat.zero_le y.width]

theorem rawMul_steps (x y : RawRat) :
    (rawMul x y).steps≤500*(x.width+y.width+1)^2 := by
  have hn := canonicalMultiply_steps_uniform x.numerator y.numerator x.width y.width x.component_le.1 y.component_le.1
  have hd := canonicalMultiply_steps_uniform x.denominator y.denominator x.width y.width x.component_le.2 y.component_le.2
  simp only [rawMul]
  nlinarith [Nat.zero_le x.width,Nat.zero_le y.width]

theorem rawDiv_steps (x y : RawRat) :
    (rawDiv x y).steps≤500*(x.width+y.width+1)^2 := by
  have hn := canonicalMultiply_steps_uniform x.numerator y.denominator x.width y.width x.component_le.1 y.component_le.2
  have hd := canonicalMultiply_steps_uniform x.denominator y.numerator x.width y.width x.component_le.2 y.component_le.1
  have hc := compare_steps y.numerator []
  have hy := y.component_le.1
  simp only [List.length_nil] at hc
  simp only [rawDiv]
  split_ifs <;> simp only <;> nlinarith [Nat.zero_le x.width,Nat.zero_le y.width]

def rawCompare (x y : RawRat) : Run (Bool × Bool) :=
  let r := rawSub x y
  let c := signedCompare (signedMagnitude r.result.negative r.result.numerator) signedZero
  ⟨c.result,r.steps+c.steps+1⟩

theorem rawCompare_correct (x y : RawRat) (hx : x.Valid) (hy : y.Valid) :
    ((rawCompare x y).result.1=true ↔ x.decode<y.decode) ∧
    ((rawCompare x y).result.2=true ↔ x.decode=y.decode) := by
  have hnum : (signedMagnitude (rawSub x y).result.negative (rawSub x y).result.numerator).decode =
      (rawSub x y).result.num := signedMagnitude_decode _ _
  have hc := signedCompare_correct
    (signedMagnitude (rawSub x y).result.negative (rawSub x y).result.numerator) signedZero
  rw [hnum,signedZero_decode] at hc
  have hd := rawSub_valid x y hx hy
  have hdQ : (0:ℚ)<value (rawSub x y).result.denominator := by exact_mod_cast hd
  have he := rawSub_decode x y hx hy
  have hn : ((rawSub x y).result.num:ℚ)<0 ↔ (rawSub x y).result.decode<0 := by
    change _ ↔ ((rawSub x y).result.num:ℚ)/(value (rawSub x y).result.denominator:ℚ)<0
    rw [div_lt_iff₀ hdQ,zero_mul]
  have hz : ((rawSub x y).result.num:ℚ)=0 ↔ (rawSub x y).result.decode=0 := by
    simp only [RawRat.decode,div_eq_zero_iff,ne_of_gt hdQ,or_false]
  simp only [rawCompare]
  constructor
  · rw [hc.1]
    have hn' : (rawSub x y).result.num<0 ↔ (rawSub x y).result.decode<0 := by exact_mod_cast hn
    rw [hn',he,sub_neg]
  · rw [hc.2]
    have hz' : (rawSub x y).result.num=0 ↔ (rawSub x y).result.decode=0 := by exact_mod_cast hz
    rw [hz',he,sub_eq_zero]

theorem rawCompare_steps (x y : RawRat) :
    (rawCompare x y).steps≤1000*(x.width+y.width+1)^2 := by
  have hr := rawSub_steps x y
  have hw := rawSub_width x y
  have hc := signedCompare_steps
    (signedMagnitude (rawSub x y).result.negative (rawSub x y).result.numerator) signedZero
  have hn := (rawSub x y).result.component_le.1
  rw [signedMagnitude_width,show signedZero.width=0 from rfl] at hc
  simp only [rawCompare]
  nlinarith [Nat.zero_le x.width,Nat.zero_le y.width]

def rawMin (x y : RawRat) : Run RawRat :=
  let c := rawCompare x y
  ⟨if c.result.1 then x else y,c.steps+1⟩

theorem rawMin_decode (x y : RawRat) (hx : x.Valid) (hy : y.Valid) :
    (rawMin x y).result.decode=min x.decode y.decode := by
  have hc := (rawCompare_correct x y hx hy).1
  simp only [rawMin]
  split_ifs with h
  · exact (min_eq_left (hc.mp h).le).symm
  · exact (min_eq_right (le_of_not_gt (fun hlt => h (hc.mpr hlt)))).symm

theorem rawMin_valid (x y : RawRat) (hx : x.Valid) (hy : y.Valid) : (rawMin x y).result.Valid := by
  simp only [rawMin]
  split_ifs <;> assumption

theorem rawMin_width (x y : RawRat) : (rawMin x y).result.width≤max x.width y.width := by
  simp only [rawMin]
  split_ifs <;> omega

theorem rawMin_steps (x y : RawRat) :
    (rawMin x y).steps≤1001*(x.width+y.width+1)^2 := by
  have hh := rawCompare_steps x y
  simp only [rawMin]
  nlinarith [Nat.zero_le x.width,Nat.zero_le y.width]

theorem rawZero_valid : rawZero.Valid := by norm_num [RawRat.Valid,rawZero,value,bit]

theorem rawOne_valid : rawOne.Valid := by norm_num [RawRat.Valid,rawOne,value,bit]

theorem rawZero_decode : rawZero.decode=0 := by norm_num [rawZero,RawRat.decode,RawRat.num,value,bit]

theorem rawOne_decode : rawOne.decode=1 := by norm_num [rawOne,RawRat.decode,RawRat.num,value,bit]

theorem rawZero_width : rawZero.width=1 := rfl

theorem rawOne_width : rawOne.width=1 := rfl

theorem rawNeg_valid (x : RawRat) (hx : x.Valid) : (rawNeg x).Valid := hx

theorem rawNeg_width (x : RawRat) : (rawNeg x).width=x.width := rfl

theorem rawAdd_valid (x y : RawRat) (hx : x.Valid) (hy : y.Valid) : (rawAdd x y).result.Valid :=
  rawSub_valid x (rawNeg y) hx hy

theorem rawAdd_width (x y : RawRat) : (rawAdd x y).result.width≤x.width+y.width+1 :=
  rawSub_width x (rawNeg y)

theorem rawAdd_steps (x y : RawRat) : (rawAdd x y).steps≤500*(x.width+y.width+1)^2 :=
  rawSub_steps x (rawNeg y)

/-- Keep a candidate unless it is zero; used by the positive-margin scan. -/
def rawNonzero (x y : RawRat) : Run RawRat :=
  let c := compare x.numerator []
  ⟨if c.result.2 then y else x,c.steps+1⟩

theorem rawNonzero_decode (x y : RawRat) (hx : x.Valid) :
    (rawNonzero x y).result.decode=if x.decode=0 then y.decode else x.decode := by
  have hc := (compare_correct x.numerator []).2
  have hd : (value x.denominator:ℚ)≠0 := by exact_mod_cast ne_of_gt hx
  have hz : x.decode=0 ↔ value x.numerator=0 := by
    cases hs : x.negative <;> simp [RawRat.decode,RawRat.num,hs,div_eq_zero_iff,hd]
  have hcz : (compare x.numerator []).result.2=true ↔ x.decode=0 := hc.trans hz.symm
  simp only [rawNonzero,hcz]
  split_ifs <;> rfl

theorem rawNonzero_valid (x y : RawRat) (hx : x.Valid) (hy : y.Valid) : (rawNonzero x y).result.Valid := by
  simp only [rawNonzero]
  split_ifs <;> assumption

theorem rawNonzero_width (x y : RawRat) : (rawNonzero x y).result.width≤max x.width y.width := by
  simp only [rawNonzero]
  split_ifs <;> omega

theorem rawNonzero_steps (x y : RawRat) :
    (rawNonzero x y).steps≤1001*(x.width+y.width+1)^2 := by
  have hh := compare_steps x.numerator []
  have hn := x.component_le.1
  simp only [List.length_nil] at hh
  simp only [rawNonzero]
  nlinarith [Nat.zero_le x.width,Nat.zero_le y.width]

#print axioms signedMagnitude_decode
#print axioms normalizeSigned_decode
#print axioms normalizeSigned_length
#print axioms normalizeSigned_steps
#print axioms rawNeg_decode
#print axioms rawSub_num
#print axioms rawSub_decode
#print axioms rawSub_valid
#print axioms rawMul_decode
#print axioms rawMul_valid
#print axioms rawDiv_decode
#print axioms rawDiv_valid
#print axioms rawAdd_decode
#print axioms signedSub_component_bound
#print axioms rawSub_width
#print axioms rawMul_width
#print axioms rawDiv_width
#print axioms RawRat.component_le
#print axioms RawRat.one_le_width
#print axioms canonicalMultiply_steps_uniform
#print axioms rawSub_steps
#print axioms rawMul_steps
#print axioms rawDiv_steps
#print axioms rawCompare_correct
#print axioms rawCompare_steps
#print axioms rawMin_decode
#print axioms rawMin_valid
#print axioms rawMin_width
#print axioms rawMin_steps
#print axioms rawZero_valid
#print axioms rawOne_valid
#print axioms rawZero_decode
#print axioms rawOne_decode
#print axioms rawNeg_valid
#print axioms rawNeg_width
#print axioms rawAdd_valid
#print axioms rawAdd_width
#print axioms rawAdd_steps
#print axioms rawNonzero_decode
#print axioms rawNonzero_valid
#print axioms rawNonzero_width
#print axioms rawNonzero_steps

end Q4.Candidate.BinaryWordArithmetic
