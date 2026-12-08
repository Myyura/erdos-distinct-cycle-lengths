import Q4.Candidate.InsertionBitPredicates
import Q4.Candidate.IntegerCoordinates

/-! Common-denominator scaling on the actual unreduced binary representation.
Products and exact quotients are computed by the proved bit-list routines;
there is no rational normalization or native integer-division leaf. -/
namespace Q4.Candidate.IntegerCoordinateBits
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConvexSeparation Q4.Candidate.IntegerCoordinates

def denominatorProduct : List RawPoint→Run Word
  | [] => ⟨[true],1⟩
  | p::ps =>
    let r := denominatorProduct ps
    let a := canonicalMultiply p.1.denominator p.2.denominator
    let b := canonicalMultiply a.result r.result
    ⟨b.result,r.steps+a.steps+b.steps+3⟩

def productValue (ps : List RawPoint) : ℕ :=
  (ps.map (fun p => value p.1.denominator*value p.2.denominator)).prod

theorem denominatorProduct_value (ps : List RawPoint) :
    value (denominatorProduct ps).result=productValue ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [denominatorProduct,canonicalMultiply_value,ih,productValue]

theorem productValue_pos (ps : List RawPoint) (hv : ∀p∈ps,p.Valid) : 0<productValue ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := hv p (by simp)
    have ht := ih (fun q hq => hv q (by simp [hq]))
    exact Nat.mul_pos (Nat.mul_pos hp.1 hp.2) ht

theorem denominator_dvd_product (ps : List RawPoint) (p : RawPoint) (hp : p∈ps) :
    value p.1.denominator∣productValue ps ∧ value p.2.denominator∣productValue ps := by
  have h : value p.1.denominator*value p.2.denominator∣productValue ps :=
    List.dvd_prod (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩

theorem denominatorProduct_width (ps : List RawPoint) (L : ℕ) (hw : ∀p∈ps,p.width≤L) :
    (denominatorProduct ps).result.length≤2*ps.length*L+1 := by
  induction ps with
  | nil => simp [denominatorProduct]
  | cons p ps ih =>
    have hp := hw p (by simp)
    have ht := ih (fun q hq => hw q (by simp [hq]))
    have h1 := canonicalMultiply_length p.1.denominator p.2.denominator
    have h2 := canonicalMultiply_length (canonicalMultiply p.1.denominator p.2.denominator).result
      (denominatorProduct ps).result
    have hp1 : p.1.denominator.length≤L := by dsimp [RawPoint.width,RawRat.width] at hp; omega
    have hp2 : p.2.denominator.length≤L := by dsimp [RawPoint.width,RawRat.width] at hp; omega
    simp only [denominatorProduct,List.length_cons]
    nlinarith only [ht,h1,h2,hp1,hp2]

theorem denominatorProduct_steps (ps : List RawPoint) (L : ℕ) (hw : ∀p∈ps,p.width≤L) :
    (denominatorProduct ps).steps≤1000*(ps.length+1)*(2*ps.length*L+2*L+2)^2 := by
  induction ps with
  | nil =>
    simp only [denominatorProduct,List.length_nil,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.mul_one]
    exact Nat.mul_pos (by decide : 0<1000) (Nat.pow_pos (by omega : 0<2*L+2))
  | cons p ps ih =>
    have hp := hw p (by simp)
    have ht := ih (fun q hq => hw q (by simp [hq]))
    have htlen := denominatorProduct_width ps L (fun q hq => hw q (by simp [hq]))
    have h1 := canonicalMultiply_length p.1.denominator p.2.denominator
    have h2 := canonicalMultiply_steps p.1.denominator p.2.denominator
    have h3 := canonicalMultiply_steps (canonicalMultiply p.1.denominator p.2.denominator).result
      (denominatorProduct ps).result
    have hp1 : p.1.denominator.length≤L := by dsimp [RawPoint.width,RawRat.width] at hp; omega
    have hp2 : p.2.denominator.length≤L := by dsimp [RawPoint.width,RawRat.width] at hp; omega
    let A := 2*ps.length*L+2*L+2
    have hfirst : (canonicalMultiply p.1.denominator p.2.denominator).steps≤50*A^2 := by
      apply h2.trans
      have ha : p.1.denominator.length+1≤A := by dsimp [A]; omega
      have hb : p.1.denominator.length+p.2.denominator.length+1≤A := by dsimp [A]; omega
      calc _≤50*A*A := Nat.mul_le_mul (Nat.mul_le_mul_left 50 ha) hb
           _=_ := by ring
    have hsecond : (canonicalMultiply (canonicalMultiply p.1.denominator p.2.denominator).result
        (denominatorProduct ps).result).steps≤50*A^2 := by
      apply h3.trans
      have ha : (canonicalMultiply p.1.denominator p.2.denominator).result.length+1≤A := by dsimp [A]; omega
      have hb : (canonicalMultiply p.1.denominator p.2.denominator).result.length+
        (denominatorProduct ps).result.length+1≤A := by dsimp [A]; omega
      calc _≤50*A*A := Nat.mul_le_mul (Nat.mul_le_mul_left 50 ha) hb
           _=_ := by ring
    have hA : 2≤A := by dsimp [A]; omega
    have hmono : A^2≤(2*(ps.length+1)*L+2*L+2)^2 := by dsimp [A]; gcongr; omega
    simp only [denominatorProduct,List.length_cons]
    have htail : (denominatorProduct ps).steps≤1000*(ps.length+1)*A^2 := ht
    calc
      _ ≤ 1000*(ps.length+2)*A^2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ hmono

def clear (D : Word) (q : RawRat) : Run Magnitude :=
  let d := divide D q.denominator
  let n := canonicalMultiply q.numerator d.result.quotient
  ⟨⟨q.negative,n.result⟩,d.steps+n.steps+2⟩

theorem clear_decode (D : Word) (q : RawRat) (hq : q.Valid) :
    (clear D q).result.decode=q.num*(value D/value q.denominator:ℕ) := by
  have he := (divide_quotient_remainder D q.denominator hq).1
  simp only [clear,Magnitude.decode,canonicalMultiply_value,he,Nat.cast_mul,RawRat.num]
  split_ifs <;> ring

theorem clear_cast (D : Word) (q : RawRat) (hq : q.Valid) (hd : value q.denominator∣value D) :
    ((clear D q).result.decode:ℚ)=(value D:ℚ)*q.decode := by
  rw [clear_decode D q hq]
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_div_charZero hd,RawRat.decode]
  ring

theorem clear_width (D : Word) (q : RawRat) :
    (clear D q).result.digits.length≤q.width+D.length := by
  have h := canonicalMultiply_length q.numerator (divide D q.denominator).result.quotient
  rw [(divide_lengths D q.denominator).1] at h
  exact h.trans (Nat.add_le_add_right (le_max_left _ _) _)

theorem clear_steps (D : Word) (q : RawRat) :
    (clear D q).steps≤200*(D.length+q.width+1)^2 := by
  have hd := divide_steps D q.denominator
  have hn := canonicalMultiply_steps q.numerator (divide D q.denominator).result.quotient
  rw [(divide_lengths D q.denominator).1] at hn
  have hnum : q.numerator.length≤q.width := le_max_left _ _
  have hden : q.denominator.length≤q.width := le_max_right _ _
  let A := D.length+q.width+1
  have hd' : (divide D q.denominator).steps≤100*A^2 := hd.trans (by
    calc _≤100*A*A := Nat.mul_le_mul (Nat.mul_le_mul_left 100 (by dsimp [A]; omega)) (by dsimp [A]; omega)
         _=_ := by ring)
  have hn' : (canonicalMultiply q.numerator (divide D q.denominator).result.quotient).steps≤50*A^2 := hn.trans (by
    calc _≤50*A*A := Nat.mul_le_mul (Nat.mul_le_mul_left 50 (by dsimp [A]; omega)) (by dsimp [A]; omega)
         _=_ := by ring)
  have ha : 1≤A := by dsimp [A]; omega
  simp only [clear]
  change _≤200*A^2
  nlinarith

abbrev IntegerPoint := Magnitude×Magnitude
def IntegerPoint.decode (p : IntegerPoint) : Q4.CleanWire.Point := (p.1.decode,p.2.decode)

def clearPoints (D : Word) : List RawPoint→Run (List IntegerPoint)
  | [] => ⟨[],1⟩
  | p::ps =>
    let x := clear D p.1
    let y := clear D p.2
    let r := clearPoints D ps
    ⟨(x.result,y.result)::r.result,x.steps+y.steps+r.steps+2⟩

def integerize (ps : List RawPoint) : Run (List IntegerPoint) :=
  let d := denominatorProduct ps
  let r := clearPoints d.result ps
  ⟨r.result,d.steps+r.steps+1⟩

theorem clearPoints_decode (D : Word) (ps : List RawPoint)
    (hv : ∀p∈ps,p.Valid) (hd : ∀p∈ps,value p.1.denominator∣value D ∧ value p.2.denominator∣value D) :
    (clearPoints D ps).result.map (fun p => fromInt p.decode)=
      ps.map (fun p => dilate (value D:ℚ) p.decode) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hv p (by simp)
    have hdiv := hd p (by simp)
    have ht := ih (fun q hq => hv q (by simp [hq])) (fun q hq => hd q (by simp [hq]))
    simp only [clearPoints,List.map_cons,ht]
    congr 1
    exact Prod.ext (clear_cast D p.1 hp.1 hdiv.1) (clear_cast D p.2 hp.2 hdiv.2)

theorem integerize_decode (ps : List RawPoint) (hv : ∀p∈ps,p.Valid) :
    (integerize ps).result.map (fun p => fromInt p.decode)=
      ps.map (fun p => dilate (productValue ps:ℚ) p.decode) := by
  have hdiv (p : RawPoint) (hp : p∈ps) : value p.1.denominator∣value (denominatorProduct ps).result ∧
      value p.2.denominator∣value (denominatorProduct ps).result := by
    rw [denominatorProduct_value]
    exact denominator_dvd_product ps p hp
  simpa only [integerize,denominatorProduct_value] using clearPoints_decode (denominatorProduct ps).result ps hv hdiv

theorem clearPoints_length (D : Word) (ps : List RawPoint) :
    (clearPoints D ps).result.length=ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [clearPoints,List.length_cons,ih]

theorem clearPoints_width (D : Word) (ps : List RawPoint) (L : ℕ) (hw : ∀p∈ps,p.width≤L) :
    ∀z∈(clearPoints D ps).result,z.1.digits.length≤L+D.length ∧ z.2.digits.length≤L+D.length := by
  induction ps with
  | nil => simp [clearPoints]
  | cons p ps ih =>
    intro z hz
    have hp := hw p (by simp)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨(clear_width D p.1).trans (Nat.add_le_add_right ((le_max_left _ _).trans hp) _),
        (clear_width D p.2).trans (Nat.add_le_add_right ((le_max_right _ _).trans hp) _)⟩
    · exact ih (fun q hq => hw q (by simp [hq])) z hz

theorem clearPoints_steps (D : Word) (ps : List RawPoint) (L : ℕ) (hw : ∀p∈ps,p.width≤L) :
    (clearPoints D ps).steps≤500*(ps.length+1)*(D.length+L+1)^2 := by
  induction ps with
  | nil =>
    change 0<500*(D.length+L+1)^2
    positivity
  | cons p ps ih =>
    have hp := hw p (by simp)
    have ht := ih (fun q hq => hw q (by simp [hq]))
    have hp1 : p.1.width≤L := (le_max_left _ _).trans hp
    have hp2 : p.2.width≤L := (le_max_right _ _).trans hp
    have hx := (clear_steps D p.1).trans (show 200*(D.length+p.1.width+1)^2≤200*(D.length+L+1)^2 by gcongr)
    have hy := (clear_steps D p.2).trans (show 200*(D.length+p.2.width+1)^2≤200*(D.length+L+1)^2 by gcongr)
    have hpos : 1≤(D.length+L+1)^2 := Nat.one_le_pow _ _ (by omega)
    simp only [clearPoints,List.length_cons]
    nlinarith only [ht,hx,hy,hpos]

/-- The actual unnormalized denominator product and every output coordinate
are represented by polynomially many bits, and all arithmetic is charged. -/
theorem integerize_resources (ps : List RawPoint) (L : ℕ) (hw : ∀p∈ps,p.width≤L) :
    (integerize ps).result.length=ps.length ∧
    (∀z∈(integerize ps).result,
      z.1.digits.length≤(2*ps.length+1)*L+1 ∧ z.2.digits.length≤(2*ps.length+1)*L+1) ∧
    (integerize ps).steps≤2000*(ps.length+1)*(2*ps.length*L+2*L+2)^2 := by
  have hd := denominatorProduct_width ps L hw
  have hdt := denominatorProduct_steps ps L hw
  have hct := clearPoints_steps (denominatorProduct ps).result ps L hw
  have hcw := clearPoints_width (denominatorProduct ps).result ps L hw
  refine ⟨clearPoints_length _ _,?_,?_⟩
  · intro z hz
    have hh := hcw z hz
    have hmax : L+(denominatorProduct ps).result.length≤(2*ps.length+1)*L+1 := by nlinarith only [hd]
    exact ⟨hh.1.trans hmax,hh.2.trans hmax⟩
  · have hsq : ((denominatorProduct ps).result.length+L+1)^2≤(2*ps.length*L+2*L+2)^2 := by
      exact Nat.pow_le_pow_left (by omega) 2
    have hc := hct.trans (Nat.mul_le_mul_left (500*(ps.length+1)) hsq)
    have hpos : 1≤(ps.length+1)*(2*ps.length*L+2*L+2)^2 :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
    simp only [integerize]
    nlinarith only [hdt,hc,hpos]

#print axioms denominatorProduct_value
#print axioms denominatorProduct_width
#print axioms denominatorProduct_steps
#print axioms clear_decode
#print axioms clear_cast
#print axioms clear_steps
#print axioms integerize_decode
#print axioms integerize_resources
end Q4.Candidate.IntegerCoordinateBits
