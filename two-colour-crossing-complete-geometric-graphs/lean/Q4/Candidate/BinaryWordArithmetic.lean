import Q4.Candidate.BinaryArithmetic

/-! Concrete little-endian Boolean-word arithmetic. No algorithm in this
module calls natural/integer multiplication, division or rational arithmetic;
those operations occur only in decoding functions and correctness statements.
`steps` charges bounded Boolean/list work per recursive transition. -/
namespace Q4.Candidate.BinaryWordArithmetic

abbrev Word := List Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

def value : Word → ℕ
  | [] => 0
  | b::bs => bit b+2*value bs

structure Run (α : Type*) where
  result : α
  steps : ℕ
  deriving Repr

def sumBit (a b c : Bool) : Bool := (a ^^ b) ^^ c
def carryBit (a b c : Bool) : Bool := (a && b) || (c && (a ^^ b))

theorem fullAdder (a b c : Bool) :
    bit (sumBit a b c)+2*bit (carryBit a b c)=bit a+bit b+bit c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Each transition uses at most six Boolean gates, a cons and fixed dispatch.
The ten-unit transition charge also covers the smaller single-word branches. -/
def addCarry : Word → Word → Bool → Run Word
  | [],[],c => ⟨if c then [true] else [],3⟩
  | a::as,[],c =>
    let r := addCarry as [] (carryBit a false c)
    ⟨sumBit a false c::r.result,r.steps+10⟩
  | [],b::bs,c =>
    let r := addCarry [] bs (carryBit false b c)
    ⟨sumBit false b c::r.result,r.steps+10⟩
  | a::as,b::bs,c =>
    let r := addCarry as bs (carryBit a b c)
    ⟨sumBit a b c::r.result,r.steps+10⟩
termination_by as bs _ => as.length+bs.length

theorem addCarry_value (as bs : Word) (c : Bool) :
    value (addCarry as bs c).result=value as+value bs+bit c := by
  induction as, bs, c using addCarry.induct with
  | case1 c => cases c <;> simp [addCarry,value,bit]
  | case2 a as c ih =>
    simp only [addCarry,value] at *
    have hh := fullAdder a false c
    change bit (sumBit a false c)+2*bit (carryBit a false c)=bit a+0+bit c at hh
    omega
  | case3 b bs c ih =>
    simp only [addCarry,value] at *
    have hh := fullAdder false b c
    change bit (sumBit false b c)+2*bit (carryBit false b c)=0+bit b+bit c at hh
    omega
  | case4 a as b bs c ih =>
    simp only [addCarry,value] at *
    have hh := fullAdder a b c
    omega

theorem addCarry_length (as bs : Word) (c : Bool) :
    (addCarry as bs c).result.length ≤ max as.length bs.length+1 := by
  induction as, bs, c using addCarry.induct with
  | case1 c => cases c <;> simp [addCarry]
  | case2 a as c ih => simp only [addCarry,List.length_cons,List.length_nil] at *; omega
  | case3 b bs c ih => simp only [addCarry,List.length_cons,List.length_nil] at *; omega
  | case4 a as b bs c ih => simp only [addCarry,List.length_cons] at *; omega

theorem addCarry_steps (as bs : Word) (c : Bool) :
    (addCarry as bs c).steps ≤ 10*(as.length+bs.length)+3 := by
  induction as, bs, c using addCarry.induct with
  | case1 c => simp [addCarry]
  | case2 a as c ih => simp only [addCarry,List.length_cons,List.length_nil] at *; omega
  | case3 b bs c ih => simp only [addCarry,List.length_cons,List.length_nil] at *; omega
  | case4 a as b bs c ih => simp only [addCarry,List.length_cons] at *; omega

def add (as bs : Word) : Run Word := addCarry as bs false

theorem add_value (as bs : Word) : value (add as bs).result=value as+value bs := by
  simpa only [add,bit,Bool.false_eq_true,ite_false,Nat.add_zero] using addCarry_value as bs false

theorem add_length (as bs : Word) : (add as bs).result.length≤max as.length bs.length+1 :=
  addCarry_length as bs false

theorem add_steps (as bs : Word) : (add as bs).steps≤10*(as.length+bs.length)+3 :=
  addCarry_steps as bs false

/-- Returns `(less,equal)`, inspecting more significant bits recursively.
Leading zeroes are allowed and require no normalization. -/
def compare : Word → Word → Run (Bool × Bool)
  | [],[] => ⟨(false,true),3⟩
  | a::as,[] =>
    let r := compare as []
    ⟨(r.result.1,r.result.2 && !a),r.steps+10⟩
  | [],b::bs =>
    let r := compare [] bs
    ⟨(r.result.1 || (r.result.2 && b),r.result.2 && !b),r.steps+10⟩
  | a::as,b::bs =>
    let r := compare as bs
    ⟨(r.result.1 || (r.result.2 && !a && b),r.result.2 && (a==b)),r.steps+10⟩
termination_by as bs => as.length+bs.length

theorem compare_correct (as bs : Word) :
    ((compare as bs).result.1=true ↔ value as<value bs) ∧
    ((compare as bs).result.2=true ↔ value as=value bs) := by
  induction as, bs using compare.induct with
  | case1 => simp [compare,value]
  | case2 a as ih =>
    cases a <;> simp_all [compare,value,bit]
  | case3 b bs ih =>
    cases b <;> simp_all [compare,value,bit] <;> omega
  | case4 a as b bs ih =>
    cases a <;> cases b <;> simp_all [compare,value,bit] <;> omega

theorem compare_steps (as bs : Word) :
    (compare as bs).steps ≤ 10*(as.length+bs.length)+3 := by
  induction as, bs using compare.induct with
  | case1 => simp [compare]
  | case2 a as ih => simp only [compare,List.length_cons,List.length_nil] at *; omega
  | case3 b bs ih => simp only [compare,List.length_cons,List.length_nil] at *; omega
  | case4 a as b bs ih => simp only [compare,List.length_cons] at *; omega

/-- Schoolbook shift-and-add multiplication; all multiplication in the
algorithm is performed by Boolean-word addition and consing a zero bit. -/
def multiply : Word → Word → Run Word
  | [],_ => ⟨[],3⟩
  | a::as,bs =>
    let r := multiply as bs
    if a then
      let s := add bs (false::r.result)
      ⟨s.result,r.steps+s.steps+3⟩
    else ⟨false::r.result,r.steps+3⟩

theorem multiply_value (as bs : Word) : value (multiply as bs).result=value as*value bs := by
  induction as with
  | nil => simp [multiply,value]
  | cons a as ih =>
    cases a
    · simp [multiply,value,bit,ih,Nat.mul_assoc]
    · simp [multiply,add_value,value,bit,ih]
      ring

theorem multiply_length (as bs : Word) : (multiply as bs).result.length≤2*as.length+bs.length := by
  induction as with
  | nil => simp [multiply]
  | cons a as ih =>
    cases a
    · simp only [multiply,Bool.false_eq_true,ite_false,List.length_cons] at *
      omega
    · have hh := add_length bs (false::(multiply as bs).result)
      simp only [multiply,ite_true,List.length_cons] at *
      omega

theorem multiply_steps (as bs : Word) :
    (multiply as bs).steps≤40*(as.length+1)*(as.length+bs.length+1) := by
  induction as with
  | nil => simp [multiply]; omega
  | cons a as ih =>
    have hl := multiply_length as bs
    cases a
    · simp only [multiply,Bool.false_eq_true,ite_false,List.length_cons] at *
      nlinarith
    · have hs := add_steps bs (false::(multiply as bs).result)
      simp only [multiply,ite_true,List.length_cons] at *
      nlinarith

/-- A signed integer is a difference of two unsigned binary words. This
redundant encoding makes subtraction an exact swap-and-add operation. -/
structure SignedWord where
  pos : Word
  neg : Word
  deriving Repr

def SignedWord.decode (x : SignedWord) : ℤ := (value x.pos:ℤ)-(value x.neg:ℤ)
def SignedWord.width (x : SignedWord) : ℕ := x.pos.length+x.neg.length

def signedZero : SignedWord := ⟨[],[]⟩
def signedOne : SignedWord := ⟨[true],[]⟩

def signedSub (x y : SignedWord) : Run SignedWord :=
  let p := add x.pos y.neg
  let n := add x.neg y.pos
  ⟨⟨p.result,n.result⟩,p.steps+n.steps+1⟩

theorem signedSub_decode (x y : SignedWord) :
    (signedSub x y).result.decode=x.decode-y.decode := by
  simp only [signedSub,SignedWord.decode,add_value,Nat.cast_add]
  ring

theorem signedSub_width (x y : SignedWord) :
    (signedSub x y).result.width≤x.width+y.width+2 := by
  have hp := add_length x.pos y.neg
  have hn := add_length x.neg y.pos
  simp only [signedSub,SignedWord.width]
  omega

theorem signedSub_steps (x y : SignedWord) :
    (signedSub x y).steps≤10*(x.width+y.width)+7 := by
  have hp := add_steps x.pos y.neg
  have hn := add_steps x.neg y.pos
  simp only [signedSub,SignedWord.width]
  omega

def signedMul (x y : SignedWord) : Run SignedWord :=
  let pp := multiply x.pos y.pos
  let nn := multiply x.neg y.neg
  let pn := multiply x.pos y.neg
  let np := multiply x.neg y.pos
  let p := add pp.result nn.result
  let n := add pn.result np.result
  ⟨⟨p.result,n.result⟩,pp.steps+nn.steps+pn.steps+np.steps+p.steps+n.steps+1⟩

theorem signedMul_decode (x y : SignedWord) :
    (signedMul x y).result.decode=x.decode*y.decode := by
  simp only [signedMul,SignedWord.decode,add_value,multiply_value,Nat.cast_add,Nat.cast_mul]
  ring

theorem signedMul_width (x y : SignedWord) :
    (signedMul x y).result.width≤4*x.width+2*y.width+2 := by
  have hpp := multiply_length x.pos y.pos
  have hnn := multiply_length x.neg y.neg
  have hpn := multiply_length x.pos y.neg
  have hnp := multiply_length x.neg y.pos
  have hp := add_length (multiply x.pos y.pos).result (multiply x.neg y.neg).result
  have hn := add_length (multiply x.pos y.neg).result (multiply x.neg y.pos).result
  simp only [signedMul,SignedWord.width]
  omega

theorem signedMul_steps (x y : SignedWord) :
    (signedMul x y).steps≤400*(x.width+y.width+1)^2 := by
  have hpp := multiply_steps x.pos y.pos
  have hnn := multiply_steps x.neg y.neg
  have hpn := multiply_steps x.pos y.neg
  have hnp := multiply_steps x.neg y.pos
  have lpp := multiply_length x.pos y.pos
  have lnn := multiply_length x.neg y.neg
  have lpn := multiply_length x.pos y.neg
  have lnp := multiply_length x.neg y.pos
  have hp := add_steps (multiply x.pos y.pos).result (multiply x.neg y.neg).result
  have hn := add_steps (multiply x.pos y.neg).result (multiply x.neg y.pos).result
  simp only [signedMul,SignedWord.width]
  nlinarith

def signedCompare (x y : SignedWord) : Run (Bool × Bool) :=
  let p := add x.pos y.neg
  let n := add x.neg y.pos
  let c := compare p.result n.result
  ⟨c.result,p.steps+n.steps+c.steps+1⟩

theorem signedCompare_correct (x y : SignedWord) :
    ((signedCompare x y).result.1=true ↔ x.decode<y.decode) ∧
    ((signedCompare x y).result.2=true ↔ x.decode=y.decode) := by
  have h := compare_correct (add x.pos y.neg).result (add x.neg y.pos).result
  simp only [add_value] at h
  simp only [signedCompare,SignedWord.decode]
  constructor
  · rw [h.1]
    omega
  · rw [h.2]
    omega

theorem signedCompare_steps (x y : SignedWord) :
    (signedCompare x y).steps≤20*(x.width+y.width)+30 := by
  have hp := add_steps x.pos y.neg
  have hn := add_steps x.neg y.pos
  have lp := add_length x.pos y.neg
  have ln := add_length x.neg y.pos
  have hc := compare_steps (add x.pos y.neg).result (add x.neg y.pos).result
  simp only [signedCompare,SignedWord.width]
  omega

theorem signedZero_decode : signedZero.decode=0 := rfl

theorem signedOne_decode : signedOne.decode=1 := rfl

#print axioms fullAdder
#print axioms addCarry_value
#print axioms addCarry_length
#print axioms addCarry_steps
#print axioms add_value
#print axioms add_length
#print axioms add_steps
#print axioms compare_correct
#print axioms compare_steps
#print axioms multiply_value
#print axioms multiply_length
#print axioms multiply_steps
#print axioms signedSub_decode
#print axioms signedSub_width
#print axioms signedSub_steps
#print axioms signedMul_decode
#print axioms signedMul_width
#print axioms signedMul_steps
#print axioms signedCompare_correct
#print axioms signedCompare_steps
#print axioms signedZero_decode
#print axioms signedOne_decode

end Q4.Candidate.BinaryWordArithmetic
