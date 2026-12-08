import Q4.Candidate.BinaryWordArithmetic

/-! Borrow subtraction and binary long division using only Boolean-word
operations. Division reads the dividend once from high to low significance,
with one comparison and at most one subtraction per bit. -/
namespace Q4.Candidate.BinaryWordArithmetic

def borrowBit (a b c : Bool) : Bool := (!a && (b || c)) || (b && c)

theorem fullSubtractor (a b c : Bool) :
    bit (sumBit a b c)+bit b+bit c=bit a+2*bit (borrowBit a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def subtractBorrow : Word → Word → Bool → Run (Word × Bool)
  | [],[],c => ⟨([],c),3⟩
  | a::as,[],c =>
    let r := subtractBorrow as [] (borrowBit a false c)
    ⟨(sumBit a false c::r.result.1,r.result.2),r.steps+10⟩
  | [],b::bs,c =>
    let r := subtractBorrow [] bs (borrowBit false b c)
    ⟨(sumBit false b c::r.result.1,r.result.2),r.steps+10⟩
  | a::as,b::bs,c =>
    let r := subtractBorrow as bs (borrowBit a b c)
    ⟨(sumBit a b c::r.result.1,r.result.2),r.steps+10⟩
termination_by as bs _ => as.length+bs.length

theorem subtractBorrow_length (as bs : Word) (c : Bool) :
    (subtractBorrow as bs c).result.1.length=max as.length bs.length := by
  induction as,bs,c using subtractBorrow.induct with
  | case1 c => simp [subtractBorrow]
  | case2 a as c ih => simp only [subtractBorrow,List.length_cons,List.length_nil] at *; omega
  | case3 b bs c ih => simp only [subtractBorrow,List.length_cons,List.length_nil] at *; omega
  | case4 a as b bs c ih => simp only [subtractBorrow,List.length_cons] at *; omega

theorem subtractBorrow_value (as bs : Word) (c : Bool) :
    value (subtractBorrow as bs c).result.1+value bs+bit c =
      value as+2^(max as.length bs.length)*bit (subtractBorrow as bs c).result.2 := by
  induction as,bs,c using subtractBorrow.induct with
  | case1 c => simp [subtractBorrow,value]
  | case2 a as c ih =>
    have hh := fullSubtractor a false c
    change bit (sumBit a false c)+0+bit c=bit a+2*bit (borrowBit a false c) at hh
    simp only [subtractBorrow,value,List.length_cons,List.length_nil,max_eq_left (Nat.zero_le _),pow_succ] at *
    nlinarith
  | case3 b bs c ih =>
    have hh := fullSubtractor false b c
    change bit (sumBit false b c)+bit b+bit c=0+2*bit (borrowBit false b c) at hh
    simp only [subtractBorrow,value,List.length_cons,List.length_nil,max_eq_right (Nat.zero_le _),pow_succ] at *
    nlinarith
  | case4 a as b bs c ih =>
    have hh := fullSubtractor a b c
    simp only [subtractBorrow,value,List.length_cons,max_add_add_right,pow_succ] at *
    nlinarith

theorem subtractBorrow_steps (as bs : Word) (c : Bool) :
    (subtractBorrow as bs c).steps ≤ 10*(as.length+bs.length)+3 := by
  induction as,bs,c using subtractBorrow.induct with
  | case1 c => simp [subtractBorrow]
  | case2 a as c ih => simp only [subtractBorrow,List.length_cons,List.length_nil] at *; omega
  | case3 b bs c ih => simp only [subtractBorrow,List.length_cons,List.length_nil] at *; omega
  | case4 a as b bs c ih => simp only [subtractBorrow,List.length_cons] at *; omega

theorem value_lt_pow_length (as : Word) : value as<2^as.length := by
  induction as with
  | nil => simp [value]
  | cons a as ih => cases a <;> simp [value,bit,pow_succ] at * <;> omega

/-- Natural subtraction, used only when the first decoded word is larger. -/
def subtract (as bs : Word) : Run Word :=
  let r := subtractBorrow as bs false
  ⟨r.result.1,r.steps⟩

theorem subtract_value (as bs : Word) (h : value bs≤value as) :
    value (subtract as bs).result+value bs=value as := by
  have hh := subtractBorrow_value as bs false
  have hl := value_lt_pow_length (subtractBorrow as bs false).result.1
  rw [subtractBorrow_length] at hl
  have hb : (subtractBorrow as bs false).result.2=false := by
    cases he : (subtractBorrow as bs false).result.2
    · rfl
    · simp only [he,bit,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.mul_one] at hh
      omega
  simpa only [subtract,hb,bit,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.mul_zero] using hh

theorem subtract_length (as bs : Word) : (subtract as bs).result.length=max as.length bs.length :=
  subtractBorrow_length as bs false

theorem subtract_steps (as bs : Word) : (subtract as bs).steps≤10*(as.length+bs.length)+3 :=
  subtractBorrow_steps as bs false

structure Division where
  quotient : Word
  remainder : Word
  deriving Repr

def divide : Word → Word → Run Division
  | [],_ => ⟨⟨[],[]⟩,3⟩
  | a::as,d =>
    let old := divide as d
    let next := a::old.result.remainder
    let c := compare next d
    if c.result.1 then
      ⟨⟨false::old.result.quotient,next⟩,old.steps+c.steps+5⟩
    else
      let r := subtract next d
      ⟨⟨true::old.result.quotient,r.result⟩,old.steps+c.steps+r.steps+5⟩

theorem divide_correct (as d : Word) (hd : 0<value d) :
    value (divide as d).result.quotient*value d+value (divide as d).result.remainder=value as ∧
      value (divide as d).result.remainder<value d := by
  induction as with
  | nil => simpa [divide,value] using hd
  | cons a as ih =>
    have hc := compare_correct (a::(divide as d).result.remainder) d
    have hb : bit a≤1 := by cases a <;> decide
    simp only [divide]
    split_ifs with hlt
    · have hl := hc.1.mp hlt
      simp only [value,bit,Bool.false_eq_true,ite_false,zero_add] at *
      constructor
      · nlinarith [ih.1]
      · exact hl
    · have hge : value d≤value (a::(divide as d).result.remainder) := by
        have hn : ¬ value (a::(divide as d).result.remainder)<value d := by
          intro h; exact hlt (hc.1.mpr h)
        omega
      have hs := subtract_value (a::(divide as d).result.remainder) d hge
      simp only [value] at hs hge
      simp only [value,show bit true=1 from rfl]
      constructor
      · nlinarith [ih.1]
      · have hb' : bit a≤1 := hb
        nlinarith [ih.2]

theorem divide_lengths (as d : Word) :
    (divide as d).result.quotient.length=as.length ∧
      (divide as d).result.remainder.length≤as.length+d.length := by
  induction as with
  | nil => simp [divide]
  | cons a as ih =>
    have hl := subtract_length (a::(divide as d).result.remainder) d
    simp only [divide]
    split_ifs <;> simp only [List.length_cons] at * <;> constructor <;> omega

theorem divide_steps (as d : Word) :
    (divide as d).steps≤100*(as.length+1)*(as.length+d.length+1) := by
  induction as with
  | nil => simp [divide]; omega
  | cons a as ih =>
    have hl := (divide_lengths as d).2
    have hc := compare_steps (a::(divide as d).result.remainder) d
    have hs := subtract_steps (a::(divide as d).result.remainder) d
    simp only [divide]
    split_ifs <;> simp only [List.length_cons] at * <;> nlinarith

theorem divide_quotient_remainder (as d : Word) (hd : 0<value d) :
    value (divide as d).result.quotient=value as/value d ∧
      value (divide as d).result.remainder=value as%value d := by
  have hh := divide_correct as d hd
  have he := (Nat.div_mod_unique hd).mpr (show
    value (divide as d).result.remainder+value d*value (divide as d).result.quotient=value as ∧
      value (divide as d).result.remainder<value d from ⟨by nlinarith [hh.1],hh.2⟩)
  exact ⟨he.1.symm,he.2.symm⟩

#print axioms fullSubtractor
#print axioms subtractBorrow_length
#print axioms subtractBorrow_value
#print axioms subtractBorrow_steps
#print axioms value_lt_pow_length
#print axioms subtract_value
#print axioms subtract_length
#print axioms subtract_steps
#print axioms divide_correct
#print axioms divide_lengths
#print axioms divide_steps
#print axioms divide_quotient_remainder

end Q4.Candidate.BinaryWordArithmetic
