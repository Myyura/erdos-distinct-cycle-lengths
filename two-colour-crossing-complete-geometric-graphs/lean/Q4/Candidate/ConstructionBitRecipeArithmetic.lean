import Q4.Candidate.ConstructionBitBaselineThreshold
import Q4.Candidate.ComputedRecipe

/-! Binary arithmetic used to compute the actual recipe multiplicities.
No multiplicity or division result is supplied as an input certificate. -/
namespace Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.BinaryWordArithmetic
open Q4.Candidate.ConstructionBitBaselineThreshold

/-- Clamp a computed signed integer to the natural numbers. -/
def naturalPart (z : SignedWord) : Run Word :=
  let s := normalizeSigned z
  ⟨if s.result.negative then [] else s.result.digits,s.steps+1⟩

theorem naturalPart_value (z : SignedWord) : value (naturalPart z).result=z.decode.toNat := by
  have h := normalizeSigned_decode z
  simp only [naturalPart]
  cases hs : (normalizeSigned z).result.negative <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · simp only [Magnitude.decode,hs,Bool.false_eq_true,ite_false] at h
    rw [←h,Int.toNat_natCast]
  · simp only [Magnitude.decode,hs,ite_true] at h
    rw [←h]
    simp [value]

theorem naturalPart_length (z : SignedWord) : (naturalPart z).result.length≤z.width := by
  have h := normalizeSigned_length z
  simp only [naturalPart]
  split_ifs
  · exact Nat.zero_le _
  · exact h.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem naturalPart_steps (z : SignedWord) : (naturalPart z).steps≤30*z.width+11 := by
  have h := normalizeSigned_steps z
  simp only [naturalPart]
  omega

def ceilRaw (x : RawRat) : Run Word :=
  let r := roundDivide (signedMagnitude x.negative x.numerator) x.denominator
  let n := naturalPart r.result.2
  ⟨n.result,r.steps+n.steps+1⟩

theorem ceilRaw_value (x : RawRat) (hx : x.Valid) : value (ceilRaw x).result=Nat.ceil x.decode := by
  simp only [ceilRaw,naturalPart_value]
  rw [(roundDivide_decode _ _ hx).2,signedMagnitude_num]
  exact Int.ceil_toNat x.decode

theorem ceilRaw_length (x : RawRat) : (ceilRaw x).result.length≤x.width+2 := by
  have h := (roundDivide_width (signedMagnitude x.negative x.numerator) x.denominator).2
  rw [BinaryWordArithmetic.signedMagnitude_width] at h
  exact (naturalPart_length _).trans (h.trans (Nat.add_le_add_right x.component_le.1 _))

theorem ceilRaw_steps (x : RawRat) : (ceilRaw x).steps≤2000*(x.width+2)^2 := by
  have h := roundDivide_steps (signedMagnitude x.negative x.numerator) x.denominator
  have hw := (roundDivide_width (signedMagnitude x.negative x.numerator) x.denominator).2
  have hn := naturalPart_steps (roundDivide (signedMagnitude x.negative x.numerator) x.denominator).result.2
  rw [BinaryWordArithmetic.signedMagnitude_width] at h hw
  have hc := x.component_le
  simp only [ceilRaw]
  have hh : (roundDivide (signedMagnitude x.negative x.numerator) x.denominator).steps≤400*(2*x.width+1)^2 :=
    h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  nlinarith

/-- Exact greedy count, including the specification's zero-weight branch. -/
def copiesRun (R T w : Word) : Run Word :=
  let c := BinaryWordArithmetic.compare R T
  if c.result.1 then
    let z := BinaryWordArithmetic.compare w []
    if z.result.2 then ⟨[true],c.steps+z.steps+2⟩ else
      let a := subtract T R
      let b := subtract a.result [true]
      let d := divide b.result w
      let e := add d.result.quotient [true]
      let f := trim e.result
      ⟨f.result,c.steps+z.steps+a.steps+b.steps+d.steps+e.steps+f.steps+6⟩
  else ⟨[],c.steps+1⟩

theorem copiesRun_value (R T w : Word) :
    value (copiesRun R T w).result=RankCorrection.copiesNeeded (value R) (value T) (value w) := by
  have hc := (compare_correct R T).1
  have hz := (compare_correct w []).2
  simp only [copiesRun]
  split_ifs with h hzero
  · have hlt := hc.mp h
    have hw : value w=0 := hz.mp hzero
    simp [RankCorrection.copiesNeeded,hlt,hw,value,bit]
  · have hlt := hc.mp h
    have hw : 0<value w := by
      have hn : value w≠0 := fun he => hzero (hz.mpr he)
      omega
    have ha := subtract_value T R hlt.le
    have hb := subtract_value (subtract T R).result [true] (by simp [value,bit]; omega)
    have he : value (subtract (subtract T R).result [true]).result=value T-value R-1 := by
      simp only [value,bit,ite_true] at hb
      omega
    rw [trim_value,add_value,(divide_quotient_remainder _ _ hw).1,he]
    simp [RankCorrection.copiesNeeded,hlt,value,bit]
  · have hge : ¬value R<value T := fun he => h (hc.mpr he)
    simp [RankCorrection.copiesNeeded,hge,value]

theorem copiesRun_length (R T w : Word) :
    (copiesRun R T w).result.length≤max R.length T.length+3 := by
  have ht := trim_length (add (divide (subtract (subtract T R).result [true]).result w).result.quotient [true]).result
  have he := add_length (divide (subtract (subtract T R).result [true]).result w).result.quotient [true]
  have hd := (divide_lengths (subtract (subtract T R).result [true]).result w).1
  rw [subtract_length,subtract_length] at hd
  simp only [List.length_cons,List.length_nil] at he hd
  simp only [copiesRun]
  split_ifs <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem copiesRun_steps (R T w : Word) (L : ℕ)
    (hR : R.length≤L) (hT : T.length≤L) (hw : w.length≤L) :
    (copiesRun R T w).steps≤2000*(L+3)^2 := by
  let a := subtract T R
  let b := subtract a.result [true]
  let d := divide b.result w
  let e := add d.result.quotient [true]
  have hc := compare_steps R T
  have hz := compare_steps w []
  have ha := subtract_steps T R
  have hb := subtract_steps a.result [true]
  have hd := divide_steps b.result w
  have he := add_steps d.result.quotient [true]
  have hf := trim_steps e.result
  have la : a.result.length≤L := by simpa only [a,subtract_length] using max_le hT hR
  have lb : b.result.length≤L+1 := by simp only [b,subtract_length,List.length_cons,List.length_nil]; omega
  have ld : d.result.quotient.length≤L+1 := ((divide_lengths b.result w).1.le).trans lb
  have le : e.result.length≤L+3 := by
    have hh := add_length d.result.quotient [true]
    simp only [List.length_cons,List.length_nil] at hh
    exact hh.trans (by omega)
  have hdd : d.steps≤100*(L+2)*(2*L+2) :=
    hd.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  simp only [List.length_cons,List.length_nil] at hc hz hb he
  simp only [copiesRun]
  split_ifs
  · nlinarith
  · change (BinaryWordArithmetic.compare R T).steps+(BinaryWordArithmetic.compare w []).steps+a.steps+b.steps+d.steps+e.steps+(trim e.result).steps+6≤_
    nlinarith
  · nlinarith

/-- Explicit list reads; no arbitrary weight callback is charged as one step. -/
def readWord : List Word → ℕ → Run Word
  | [],_ => ⟨[],1⟩
  | x::_,0 => ⟨x,1⟩
  | _::xs,n+1 => let r := readWord xs n; ⟨r.result,r.steps+1⟩

theorem readWord_value (ws : List Word) (i : ℕ) : (readWord ws i).result=(ws[i]?).getD [] := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => cases i <;> simp [readWord,ih]

theorem readWord_length (ws : List Word) (i L : ℕ) (h : ∀w∈ws,w.length≤L) :
    (readWord ws i).result.length≤L := by
  induction ws generalizing i with
  | nil => simp [readWord]
  | cons w ws ih =>
    cases i
    · exact h w (by simp)
    · exact ih _ (fun w hw => h w (by simp [hw]))

theorem readWord_steps (ws : List Word) (i : ℕ) : (readWord ws i).steps≤ws.length+1 := by
  induction ws generalizing i with
  | nil => simp [readWord]
  | cons w ws ih => cases i <;> simp [readWord]; have hh := ih ‹ℕ›; omega

#print axioms naturalPart_value
#print axioms ceilRaw_value
#print axioms ceilRaw_length
#print axioms ceilRaw_steps
#print axioms copiesRun_value
#print axioms copiesRun_length
#print axioms copiesRun_steps
#print axioms readWord_value
#print axioms readWord_steps
end Q4.Candidate.ConstructionBitRecipe
