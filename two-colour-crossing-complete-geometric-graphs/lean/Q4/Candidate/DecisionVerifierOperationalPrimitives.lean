import Q4.Candidate.DecisionVerifierPolynomial

/-!
Inductive operational rules for the Boolean-word primitives used by the closed
verifier.  These judgments generate results and transition charges from finitely
many constructor/Boolean rules.  They are not equalities to an arbitrary `Run`.
The charge 10 covers a fixed full-adder/dispatch/cons sequence; 3 covers its
base and fixed glue.  Word arithmetic is entirely decomposed into these rules.
-/
namespace Q4.Candidate.DecisionVerifier.Program.Operational
open Q4.Candidate Q4.Candidate.DecisionVerifier
open Q4.Candidate.DecisionVerifier.Program
open BinaryWordArithmetic

inductive Add : Word → Word → Bool → Word → ℕ → Prop
  | nil (carry : Bool) : Add [] [] carry (if carry then [true] else []) 3
  | left (a : Bool) (as : Word) (carry : Bool) (r : Word) (t : ℕ)
      (tail : Add as [] (carryBit a false carry) r t) :
      Add (a::as) [] carry (sumBit a false carry::r) (t+10)
  | right (b : Bool) (bs : Word) (carry : Bool) (r : Word) (t : ℕ)
      (tail : Add [] bs (carryBit false b carry) r t) :
      Add [] (b::bs) carry (sumBit false b carry::r) (t+10)
  | both (a b : Bool) (as bs : Word) (carry : Bool) (r : Word) (t : ℕ)
      (tail : Add as bs (carryBit a b carry) r t) :
      Add (a::as) (b::bs) carry (sumBit a b carry::r) (t+10)

inductive Compare : Word → Word → (Bool × Bool) → ℕ → Prop
  | nil : Compare [] [] (false,true) 3
  | left (a : Bool) (as : Word) (r : Bool × Bool) (t : ℕ)
      (tail : Compare as [] r t) :
      Compare (a::as) [] (r.1,r.2 && !a) (t+10)
  | right (b : Bool) (bs : Word) (r : Bool × Bool) (t : ℕ)
      (tail : Compare [] bs r t) :
      Compare [] (b::bs) (r.1 || (r.2 && b),r.2 && !b) (t+10)
  | both (a b : Bool) (as bs : Word) (r : Bool × Bool) (t : ℕ)
      (tail : Compare as bs r t) :
      Compare (a::as) (b::bs) (r.1 || (r.2 && !a && b),r.2 && (a==b)) (t+10)

inductive Multiply : Word → Word → Word → ℕ → Prop
  | nil (bs : Word) : Multiply [] bs [] 3
  | zero (as bs r : Word) (t : ℕ) (tail : Multiply as bs r t) :
      Multiply (false::as) bs (false::r) (t+3)
  | one (as bs r s : Word) (t u : ℕ) (tail : Multiply as bs r t)
      (addition : Add bs (false::r) false s u) :
      Multiply (true::as) bs s (t+u+3)

inductive Subtract : SignedWord → SignedWord → SignedWord → ℕ → Prop
  | intro (x y : SignedWord) (p n : Word) (tp tn : ℕ)
      (hp : Add x.pos y.neg false p tp) (hn : Add x.neg y.pos false n tn) :
      Subtract x y ⟨p,n⟩ (tp+tn+1)

inductive SignedMultiply : SignedWord → SignedWord → SignedWord → ℕ → Prop
  | intro (x y : SignedWord) (pp nn pn np p n : Word) (tpp tnn tpn tnp tp tn : ℕ)
      (hpp : Multiply x.pos y.pos pp tpp) (hnn : Multiply x.neg y.neg nn tnn)
      (hpn : Multiply x.pos y.neg pn tpn) (hnp : Multiply x.neg y.pos np tnp)
      (hp : Add pp nn false p tp) (hn : Add pn np false n tn) :
      SignedMultiply x y ⟨p,n⟩ (tpp+tnn+tpn+tnp+tp+tn+1)

inductive SignedCompare : SignedWord → SignedWord → (Bool × Bool) → ℕ → Prop
  | intro (x y : SignedWord) (p n : Word) (r : Bool × Bool) (tp tn tc : ℕ)
      (hp : Add x.pos y.neg false p tp) (hn : Add x.neg y.pos false n tn)
      (hc : Compare p n r tc) : SignedCompare x y r (tp+tn+tc+1)

theorem add_operational (as bs : Word) (carry : Bool) :
    Add as bs carry (addCarry as bs carry).result (addCarry as bs carry).steps := by
  induction as,bs,carry using addCarry.induct with
  | case1 carry => simpa only [addCarry] using Add.nil carry
  | case2 a as carry ih => simpa only [addCarry] using Add.left a as carry _ _ ih
  | case3 b bs carry ih => simpa only [addCarry] using Add.right b bs carry _ _ ih
  | case4 a as b bs carry ih => simpa only [addCarry] using Add.both a b as bs carry _ _ ih

theorem compare_operational (as bs : Word) :
    Compare as bs (BinaryWordArithmetic.compare as bs).result (BinaryWordArithmetic.compare as bs).steps := by
  induction as,bs using BinaryWordArithmetic.compare.induct with
  | case1 => simpa only [BinaryWordArithmetic.compare] using Compare.nil
  | case2 a as ih => simpa only [BinaryWordArithmetic.compare] using Compare.left a as _ _ ih
  | case3 b bs ih => simpa only [BinaryWordArithmetic.compare] using Compare.right b bs _ _ ih
  | case4 a as b bs ih => simpa only [BinaryWordArithmetic.compare] using Compare.both a b as bs _ _ ih

theorem multiply_operational (as bs : Word) :
    Multiply as bs (multiply as bs).result (multiply as bs).steps := by
  induction as with
  | nil => exact .nil bs
  | cons a as ih =>
    cases a
    · simpa only [multiply,Bool.false_eq_true,ite_false] using Multiply.zero as bs _ _ ih
    · simpa only [multiply,Bool.coe_true,ite_true,add] using
        Multiply.one as bs _ _ _ _ ih (add_operational bs (false::(multiply as bs).result) false)

theorem subtract_operational (x y : SignedWord) :
    Subtract x y (signedSub x y).result (signedSub x y).steps :=
  Subtract.intro x y _ _ _ _ (add_operational x.pos y.neg false) (add_operational x.neg y.pos false)

theorem signedMultiply_operational (x y : SignedWord) :
    SignedMultiply x y (signedMul x y).result (signedMul x y).steps :=
  SignedMultiply.intro x y _ _ _ _ _ _ _ _ _ _ _ _
    (multiply_operational x.pos y.pos) (multiply_operational x.neg y.neg)
    (multiply_operational x.pos y.neg) (multiply_operational x.neg y.pos)
    (add_operational (multiply x.pos y.pos).result (multiply x.neg y.neg).result false)
    (add_operational (multiply x.pos y.neg).result (multiply x.neg y.pos).result false)

theorem signedCompare_operational (x y : SignedWord) :
    SignedCompare x y (signedCompare x y).result (signedCompare x y).steps :=
  SignedCompare.intro x y _ _ _ _ _ _ (add_operational x.pos y.neg false)
    (add_operational x.neg y.pos false) (compare_operational (add x.pos y.neg).result (add x.neg y.pos).result)

/-- Data access and structural loops inspect one constructor per transition. -/
inductive Read {α : Type*} (d : α) : List α → ℕ → α → ℕ → Prop
  | nil (i : ℕ) : Read d [] i d 1
  | zero (a : α) (as : List α) : Read d (a::as) 0 a 1
  | succ (a : α) (as : List α) (i : ℕ) (r : α) (t : ℕ)
      (tail : Read d as i r t) : Read d (a::as) (i+1) r (t+1)

inductive Length {α : Type*} : List α → ℕ → ℕ → Prop
  | nil : Length [] 0 1
  | cons (a : α) (as : List α) (n t : ℕ) (tail : Length as n t) :
      Length (a::as) (n+1) (t+1)

inductive UnaryCompare : ℕ → ℕ → (Bool × Bool) → ℕ → Prop
  | zero : UnaryCompare 0 0 (false,true) 1
  | left (j : ℕ) : UnaryCompare 0 (j+1) (true,false) 1
  | right (i : ℕ) : UnaryCompare (i+1) 0 (false,false) 1
  | both (i j : ℕ) (r : Bool × Bool) (t : ℕ) (tail : UnaryCompare i j r t) :
      UnaryCompare (i+1) (j+1) r (t+1)

inductive Append : Counter → Counter → Counter → ℕ → Prop
  | nil (bs : Counter) : Append [] bs bs 1
  | cons (a : Unit) (as bs r : Counter) (t : ℕ) (tail : Append as bs r t) :
      Append (a::as) bs (a::r) (t+1)

inductive ToWord : Counter → Word → ℕ → Prop
  | nil : ToWord [] [] 1
  | cons (a : Unit) (as : Counter) (r s : Word) (t u : ℕ)
      (tail : ToWord as r t) (addition : Add r [true] false s u) :
      ToWord (a::as) s (t+u+1)

theorem read_operational {α : Type*} (d : α) (as : List α) (i : ℕ) :
    Read d as i (readList d as i).value (readList d as i).steps := by
  induction as generalizing i with
  | nil => exact .nil i
  | cons a as ih => cases i with
    | zero => exact .zero a as
    | succ i => exact .succ a as i _ _ (ih i)

theorem length_operational {α : Type*} (as : List α) :
    Length as (lengthRun as).value (lengthRun as).steps := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons a as _ _ ih

theorem unaryCompare_operational (i j : ℕ) :
    UnaryCompare i j (unaryCompare i j).value (unaryCompare i j).steps := by
  induction i generalizing j with
  | zero => cases j with
    | zero => exact .zero
    | succ j => exact .left j
  | succ i ih => cases j with
    | zero => exact .right i
    | succ j => exact .both i j _ _ (ih j)

theorem append_operational (as bs : Counter) :
    Append as bs (appendCounter as bs).value (appendCounter as bs).steps := by
  induction as with
  | nil => exact .nil bs
  | cons a as ih => exact .cons a as bs _ _ ih

theorem toWord_operational (as : Counter) : ToWord as (unaryToWord as).result (unaryToWord as).steps := by
  induction as with
  | nil => exact .nil
  | cons a as ih => exact .cons a as _ _ _ _ ih (add_operational (unaryToWord as).result [true] false)

/-- Determinism is proved from the rules, not postulated as an axiom. -/
theorem Add.deterministic {as bs : Word} {c : Bool} {r s : Word} {t u : ℕ}
    (hr : Add as bs c r t) (hs : Add as bs c s u) : r=s ∧ t=u := by
  induction hr generalizing s u with
  | nil c => cases hs; exact ⟨rfl,rfl⟩
  | left a as c r t h ih =>
    cases hs with
    | left _ _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | right b bs c r t h ih =>
    cases hs with
    | right _ _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩
  | both a b as bs c r t h ih =>
    cases hs with
    | both _ _ _ _ _ s u h => obtain ⟨rfl,rfl⟩ := ih h; exact ⟨rfl,rfl⟩

end Q4.Candidate.DecisionVerifier.Program.Operational

#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.add_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.signedMultiply_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.toWord_operational
#print axioms Q4.Candidate.DecisionVerifier.Program.Operational.Add.deterministic
