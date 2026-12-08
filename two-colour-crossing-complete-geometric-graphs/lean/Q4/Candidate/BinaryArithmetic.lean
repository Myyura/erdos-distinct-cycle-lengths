import Q4.Candidate.IntegerCoordinates
import Mathlib.Data.Nat.Size

/-! Reduced rational bit bounds and a fixed arithmetic-expression model.
The expression evaluator below exposes every intermediate rational and the
number of rational operations. These are not claims about a Turing-machine
implementation or the bit cost of rational normalization. -/
namespace Q4.Candidate.BinaryArithmetic
open Q4.Candidate.ConvexSeparation Q4.Candidate.RationalEncoding
open Q4.Candidate.IntegerCoordinates
open scoped BigOperators

/-- Inclusive magnitude bounds for the canonical numerator and denominator. -/
def RatBitsBound (L : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^L ∧ q.den ≤ 2^L

theorem RatBitsBound.toBounded {L : ℕ} {q : ℚ} (h : RatBitsBound L q) : Bounded q (2^L) := by
  refine ⟨q.num,(q.den:ℤ),?_,?_,by exact_mod_cast q.den_ne_zero,?_⟩
  · have hh : (q.num.natAbs:ℤ) ≤ ((2^L:ℕ):ℤ) := by exact_mod_cast h.1
    simpa only [Int.natCast_natAbs] using hh
  · simpa using (show (q.den:ℤ) ≤ ((2^L:ℕ):ℤ) by exact_mod_cast h.2)
  · simpa using (Rat.num_div_den q).symm

theorem RatBitsBound.ofBounded {L : ℕ} {q : ℚ} (h : Bounded q (2^L)) : RatBitsBound L q :=
  reduced_bounds h

theorem RatBitsBound.mono {L M : ℕ} {q : ℚ} (h : RatBitsBound L q) (hLM : L≤M) : RatBitsBound M q := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) hLM
  exact ⟨h.1.trans hp,h.2.trans hp⟩

theorem RatBitsBound.add {L M : ℕ} {x y : ℚ} (hx : RatBitsBound L x) (hy : RatBitsBound M y) :
    RatBitsBound (L+M+1) (x+y) := by
  apply RatBitsBound.ofBounded
  have hh := hx.toBounded.add hy.toBounded
  have he : 2*2^L*2^M = (2:ℕ)^(L+M+1) := by rw [pow_add,pow_add]; ring
  simpa only [he] using hh

theorem RatBitsBound.neg {L : ℕ} {x : ℚ} (hx : RatBitsBound L x) : RatBitsBound L (-x) :=
  RatBitsBound.ofBounded hx.toBounded.neg

theorem RatBitsBound.sub {L M : ℕ} {x y : ℚ} (hx : RatBitsBound L x) (hy : RatBitsBound M y) :
    RatBitsBound (L+M+1) (x-y) := by simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem RatBitsBound.mul {L M : ℕ} {x y : ℚ} (hx : RatBitsBound L x) (hy : RatBitsBound M y) :
    RatBitsBound (L+M) (x*y) := by
  apply RatBitsBound.ofBounded
  simpa only [pow_add] using hx.toBounded.mul hy.toBounded

theorem RatBitsBound.div {L M : ℕ} {x y : ℚ} (hx : RatBitsBound L x) (hy : RatBitsBound M y) :
    RatBitsBound (L+M) (x/y) := by
  apply RatBitsBound.ofBounded
  simpa only [pow_add] using hx.toBounded.div hy.toBounded

theorem RatBitsBound.min {L : ℕ} {x y : ℚ} (hx : RatBitsBound L x) (hy : RatBitsBound L y) :
    RatBitsBound L (min x y) := RatBitsBound.ofBounded (hx.toBounded.min hy.toBounded)

theorem zero_bits : RatBitsBound 0 0 := by norm_num [RatBitsBound]

theorem nat_size_of_bound {m L : ℕ} (h : m≤2^L) : m.size≤L+1 := by
  simpa only [Nat.size_pow] using Nat.size_le_size h

theorem nat_bound_of_size {m L : ℕ} (h : m.size≤L) : m≤2^L := (Nat.size_le.mp h).le

theorem RatBitsBound.ofSize {L : ℕ} {q : ℚ}
    (hn : q.num.natAbs.size≤L) (hd : q.den.size≤L) : RatBitsBound L q :=
  ⟨nat_bound_of_size hn,nat_bound_of_size hd⟩

theorem RatBitsBound.size {L : ℕ} {q : ℚ} (h : RatBitsBound L q) :
    q.num.natAbs.size≤L+1 ∧ q.den.size≤L+1 := ⟨nat_size_of_bound h.1,nat_size_of_bound h.2⟩

/-- The fixed syntax used by the determinant: exact subtraction and multiplication. -/
inductive Expr (ι : Type*) where
  | var : ι → Expr ι
  | sub : Expr ι → Expr ι → Expr ι
  | mul : Expr ι → Expr ι → Expr ι
  deriving Repr

namespace Expr

def eval {ι : Type*} (env : ι → ℚ) : Expr ι → ℚ
  | .var i => env i
  | .sub a b => eval env a-eval env b
  | .mul a b => eval env a*eval env b

def budget {ι : Type*} (L : ℕ) : Expr ι → ℕ
  | .var _ => L
  | .sub a b => budget L a+budget L b+1
  | .mul a b => budget L a+budget L b

/-- Number of rational arithmetic operations, excluding variable reads. -/
def operations {ι : Type*} : Expr ι → ℕ
  | .var _ => 0
  | .sub a b => operations a+operations b+1
  | .mul a b => operations a+operations b+1

/-- A concrete evaluator records both operands' executions and the result. -/
def trace {ι : Type*} (env : ι → ℚ) : Expr ι → List ℚ
  | .var i => [env i]
  | .sub a b => trace env a++trace env b++[eval env a-eval env b]
  | .mul a b => trace env a++trace env b++[eval env a*eval env b]

theorem eval_bits {ι : Type*} (e : Expr ι) (env : ι → ℚ) (L : ℕ) (h : ∀i, RatBitsBound L (env i)) :
    RatBitsBound (budget L e) (eval env e) := by
  induction e with
  | var i => exact h i
  | sub a b ha hb => exact ha.sub hb
  | mul a b ha hb => exact ha.mul hb

theorem trace_bits {ι : Type*} (e : Expr ι) (env : ι → ℚ) (L : ℕ) (h : ∀i, RatBitsBound L (env i)) :
    ∀q∈trace env e, RatBitsBound (budget L e) q := by
  induction e with
  | var i =>
    intro q hq
    have he : q=env i := List.mem_singleton.mp hq
    simpa only [he,budget] using h i
  | sub a b ha hb =>
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · rcases List.mem_append.mp hq with hq|hq
      · exact (ha q hq).mono (by simp only [budget]; omega)
      · exact (hb q hq).mono (by simp only [budget]; omega)
    · have he := List.mem_singleton.mp hq
      subst q
      exact (eval_bits a env L h).sub (eval_bits b env L h)
  | mul a b ha hb =>
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · rcases List.mem_append.mp hq with hq|hq
      · exact (ha q hq).mono (by simp only [budget]; omega)
      · exact (hb q hq).mono (by simp only [budget]; omega)
    · have he := List.mem_singleton.mp hq
      subst q
      exact (eval_bits a env L h).mul (eval_bits b env L h)

theorem trace_length {ι : Type*} (e : Expr ι) (env : ι → ℚ) :
    (trace env e).length=2*operations e+1 := by
  induction e with
  | var i => rfl
  | sub a b ha hb => simp only [trace,List.length_append,List.length_singleton,ha,hb,operations]; omega
  | mul a b ha hb => simp only [trace,List.length_append,List.length_singleton,ha,hb,operations]; omega

end Expr

def orientationExpr : Expr (Fin 6) :=
  .sub (.mul (.sub (.var 2) (.var 0)) (.sub (.var 5) (.var 1)))
    (.mul (.sub (.var 3) (.var 1)) (.sub (.var 4) (.var 0)))

def orientationEnv (a b c : Point) : Fin 6 → ℚ := ![a.1,a.2,b.1,b.2,c.1,c.2]

theorem orientationExpr_eval (a b c : Point) :
    orientationExpr.eval (orientationEnv a b c) = orient a b c := rfl

theorem orientationExpr_budget (L : ℕ) : orientationExpr.budget L = 8*L+5 := by
  simp only [orientationExpr,Expr.budget]
  omega

theorem orientationExpr_operations : orientationExpr.operations = 7 := rfl

def PointBitsBound (L : ℕ) (p : Point) : Prop := RatBitsBound L p.1 ∧ RatBitsBound L p.2

theorem orientationEnv_bits {L : ℕ} {a b c : Point}
    (ha : PointBitsBound L a) (hb : PointBitsBound L b) (hc : PointBitsBound L c) :
    ∀i, RatBitsBound L (orientationEnv a b c i) := by
  intro i
  fin_cases i <;> simp only [orientationEnv]
  all_goals first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2 | exact hc.1 | exact hc.2

theorem orient_bits {L : ℕ} {a b c : Point}
    (ha : PointBitsBound L a) (hb : PointBitsBound L b) (hc : PointBitsBound L c) :
    RatBitsBound (8*L+5) (orient a b c) := by
  simpa only [orientationExpr_eval,orientationExpr_budget] using
    Expr.eval_bits orientationExpr (orientationEnv a b c) L (orientationEnv_bits ha hb hc)

/-- All four differences, both products and the final subtraction, including
variable reads, have bounded canonical numerator/denominator sizes. -/
theorem orientation_intermediate_sizes {L : ℕ} {a b c : Point}
    (ha : PointBitsBound L a) (hb : PointBitsBound L b) (hc : PointBitsBound L c) :
    ∀q∈orientationExpr.trace (orientationEnv a b c),
      q.num.natAbs.size≤8*L+6 ∧ q.den.size≤8*L+6 := by
  intro q hq
  have hh := (Expr.trace_bits orientationExpr (orientationEnv a b c) L (orientationEnv_bits ha hb hc) q hq).size
  simpa only [orientationExpr_budget,show 8*L+5+1=8*L+6 by omega] using hh

theorem properCross_products_bits {L : ℕ} {a b c d : Point}
    (ha : PointBitsBound L a) (hb : PointBitsBound L b)
    (hc : PointBitsBound L c) (hd : PointBitsBound L d) :
    RatBitsBound (16*L+10) (orient a b c*orient a b d) ∧
    RatBitsBound (16*L+10) (orient c d a*orient c d b) := by
  have h1 := (orient_bits ha hb hc).mul (orient_bits ha hb hd)
  have h2 := (orient_bits hc hd ha).mul (orient_bits hc hd hb)
  simpa only [show (8*L+5)+(8*L+5)=16*L+10 by omega] using And.intro h1 h2

/-- A list sum's bit budget grows linearly in the number of terms. -/
theorem sum_bits {L : ℕ} (xs : List ℚ) (h : ∀q∈xs, RatBitsBound L q) :
    RatBitsBound (xs.length*(L+1)) xs.sum := by
  induction xs with
  | nil => simpa using zero_bits
  | cons q qs ih =>
    have hh := (h q (by simp)).add (ih (fun r hr => h r (by simp [hr])))
    simpa only [List.length_cons,List.sum_cons,
      show L+qs.length*(L+1)+1=(qs.length+1)*(L+1) by ring] using hh

theorem prefix_sum_bits {L : ℕ} (xs : List ℚ) (h : ∀q∈xs, RatBitsBound L q) (k : ℕ) :
    RatBitsBound (xs.length*(L+1)) (xs.take k).sum := by
  apply (sum_bits (xs.take k) (fun q hq => h q (List.mem_of_mem_take hq))).mono
  exact Nat.mul_le_mul_right _ (by simp only [List.length_take]; exact Nat.min_le_right _ _)

theorem finite_min_bits {L : ℕ} (xs : Finset ℚ) (hx : xs.Nonempty)
    (h : ∀q∈xs, RatBitsBound L q) : RatBitsBound L (xs.min' hx) := h _ (Finset.min'_mem xs hx)

theorem foldl_min_bits {L : ℕ} (xs : List ℚ) (h : ∀q∈xs, RatBitsBound L q)
    (seed : ℚ) (hs : RatBitsBound L seed) : RatBitsBound L (xs.foldl min seed) := by
  induction xs generalizing seed with
  | nil => exact hs
  | cons q qs ih =>
    exact ih (fun r hr => h r (by simp [hr])) (min seed q) (hs.min (h q (by simp)))

theorem nat_product_bound {L : ℕ} (xs : List ℕ) (h : ∀x∈xs, x≤2^L) :
    xs.prod≤2^(xs.length*L) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := Nat.mul_le_mul (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
    simpa only [List.length_cons,List.prod_cons,←pow_add,
      show L+xs.length*L=(xs.length+1)*L by ring] using hh

def denominators {N : ℕ} (coords : Fin N → Point) : List ℕ :=
  (List.finRange N).flatMap (fun v => [(coords v).1.den,(coords v).2.den])

theorem denominators_length {N : ℕ} (coords : Fin N → Point) : (denominators coords).length=2*N := by
  simp [denominators,List.length_flatMap,List.length_finRange, Nat.mul_comm]

theorem denominator_prefix_bound {N L : ℕ} (coords : Fin N → Point)
    (h : ∀v, PointBitsBound L (coords v)) (k : ℕ) :
    ((denominators coords).take k).prod≤2^(2*N*L) := by
  have hd : ∀d∈denominators coords, d≤2^L := by
    intro d hd
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact (h v).1.2
    · exact (h v).2.2
  have hp := nat_product_bound ((denominators coords).take k)
    (fun d hd' => hd d (List.mem_of_mem_take hd'))
  apply hp.trans
  apply pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2)
  have hl : ((denominators coords).take k).length ≤ (denominators coords).length := by
    simp only [List.length_take]; exact Nat.min_le_right _ _
  rw [denominators_length] at hl
  exact Nat.mul_le_mul_right L hl

#print axioms RatBitsBound.toBounded
#print axioms RatBitsBound.ofBounded
#print axioms RatBitsBound.add
#print axioms RatBitsBound.sub
#print axioms RatBitsBound.mul
#print axioms RatBitsBound.div
#print axioms RatBitsBound.min
#print axioms RatBitsBound.ofSize
#print axioms RatBitsBound.size
#print axioms Expr.eval_bits
#print axioms Expr.trace_bits
#print axioms Expr.trace_length
#print axioms orientationExpr_eval
#print axioms orientationExpr_budget
#print axioms orientationExpr_operations
#print axioms orient_bits
#print axioms orientation_intermediate_sizes
#print axioms properCross_products_bits
#print axioms sum_bits
#print axioms prefix_sum_bits
#print axioms finite_min_bits
#print axioms foldl_min_bits
#print axioms nat_product_bound
#print axioms denominators_length
#print axioms denominator_prefix_bound

end Q4.Candidate.BinaryArithmetic
