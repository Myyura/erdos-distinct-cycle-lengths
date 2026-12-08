import Q4.Candidate.DecisionVerifierResources

/-!
Closed syntax for the decision verifier.  There are no arbitrary Lean-function
leaves in this language.  The only data reads are input coordinates, four loop
indices, and certificate bits; the only unbounded arithmetic is integer
subtraction and multiplication.  Rational expressions are compiled to
unnormalized integer numerator/denominator expressions, so an implementation
needs no rational gcd or normalization during verification.

This module establishes syntax and exact denotational correctness.  `eval` is
the mathematical semantics, not a claim about the runtime of Lean's Int/Rat
implementation.  A bit-level interpreter must separately implement these
finite constructors and prove its correspondence and resource bound.
-/
namespace Q4.Candidate.DecisionVerifier.Program
open Q4.Candidate.ConvexSeparation Q4.Candidate.CompleteDrawing
open Q4.Candidate.DecisionVerifier

inductive Slot where | first | second | third | fourth
  deriving DecidableEq, Repr
inductive Axis where | x | y
  deriving DecidableEq, Repr

structure Env where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Repr

def Env.get (e : Env) : Slot → ℕ
  | .first => e.a | .second => e.b | .third => e.c | .fourth => e.d

def pointAt (x : Input) (e : Env) (s : Slot) : Point :=
  (x.points[e.get s]?).getD (0,0)

def coordAt (x : Input) (e : Env) (s : Slot) : Axis → ℚ
  | .x => (pointAt x e s).1
  | .y => (pointAt x e s).2

/-- This finite grammar is the entire arithmetic instruction set. -/
inductive IntExpr where
  | zero
  | num (slot : Slot) (axis : Axis)
  | den (slot : Slot) (axis : Axis)
  | sub (left right : IntExpr)
  | mul (left right : IntExpr)
  deriving Repr

def IntExpr.eval (x : Input) (e : Env) : IntExpr → ℤ
  | .zero => 0
  | .num s a => (coordAt x e s a).num
  | .den s a => ((coordAt x e s a).den:ℤ)
  | .sub l r => l.eval x e-r.eval x e
  | .mul l r => l.eval x e*r.eval x e

inductive RatExpr where
  | coord (slot : Slot) (axis : Axis)
  | sub (left right : RatExpr)
  | mul (left right : RatExpr)
  deriving Repr

def RatExpr.eval (x : Input) (e : Env) : RatExpr → ℚ
  | .coord s a => coordAt x e s a
  | .sub l r => l.eval x e-r.eval x e
  | .mul l r => l.eval x e*r.eval x e

/-- Schoolbook, unreduced rational arithmetic expressed entirely in integer
syntax.  Both products in subtraction are explicit, as is the denominator. -/
def RatExpr.compile : RatExpr → IntExpr × IntExpr
  | .coord s a => (.num s a,.den s a)
  | .sub l r =>
    let p := l.compile; let q := r.compile
    (.sub (.mul p.1 q.2) (.mul q.1 p.2),.mul p.2 q.2)
  | .mul l r =>
    let p := l.compile; let q := r.compile
    (.mul p.1 q.1,.mul p.2 q.2)

theorem RatExpr.den_positive (r : RatExpr) (x : Input) (e : Env) :
    0 < r.compile.2.eval x e := by
  induction r with
  | coord s a =>
    simp only [compile,IntExpr.eval]
    exact_mod_cast (coordAt x e s a).den_pos
  | sub l r ihl ihr => exact mul_pos ihl ihr
  | mul l r ihl ihr => exact mul_pos ihl ihr

theorem RatExpr.compile_correct (r : RatExpr) (x : Input) (e : Env) :
    (r.compile.1.eval x e : ℚ)/(r.compile.2.eval x e : ℚ) = r.eval x e := by
  induction r with
  | coord s a =>
    simp only [compile,IntExpr.eval,eval,Int.cast_natCast]
    exact Rat.num_div_den _
  | sub l r ihl ihr =>
    have hl : (l.compile.2.eval x e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (l.den_positive x e))
    have hr : (r.compile.2.eval x e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r.den_positive x e))
    simp only [compile,IntExpr.eval,eval,Int.cast_sub,Int.cast_mul]
    rw [←ihl,←ihr]
    field_simp
  | mul l r ihl ihr =>
    simp only [compile,IntExpr.eval,eval,Int.cast_mul]
    rw [←ihl,←ihr]
    ring

theorem RatExpr.num_eq_zero (r : RatExpr) (x : Input) (e : Env) :
    r.compile.1.eval x e = 0 ↔ r.eval x e = 0 := by
  have hd : (r.compile.2.eval x e : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r.den_positive x e))
  have h := r.compile_correct x e
  rw [←h,div_eq_zero_iff,or_iff_left hd]
  norm_cast

theorem RatExpr.num_lt_zero (r : RatExpr) (x : Input) (e : Env) :
    r.compile.1.eval x e < 0 ↔ r.eval x e < 0 := by
  have hd : (0:ℚ) < r.compile.2.eval x e := by exact_mod_cast r.den_positive x e
  rw [←r.compile_correct x e,div_lt_iff₀ hd]
  simp only [zero_mul]
  norm_cast

def orientation (a b c : Slot) : RatExpr :=
  .sub (.mul (.sub (.coord b .x) (.coord a .x)) (.sub (.coord c .y) (.coord a .y)))
       (.mul (.sub (.coord b .y) (.coord a .y)) (.sub (.coord c .x) (.coord a .x)))

theorem orientation_eval (x : Input) (e : Env) (a b c : Slot) :
    (orientation a b c).eval x e = orient (pointAt x e a) (pointAt x e b) (pointAt x e c) := rfl

inductive BoolExpr where
  | indexEq (a b : Slot)
  | indexLt (a b : Slot)
  | intZero (e : IntExpr)
  | intNeg (e : IntExpr)
  | colorEq (a b c d : Slot)
  | and (left right : BoolExpr)
  | or (left right : BoolExpr)
  | not (body : BoolExpr)
  deriving Repr

def BoolExpr.eval (x : Input) (cert : Certificate) (e : Env) : BoolExpr → Bool
  | .indexEq a b => decide (e.get a=e.get b)
  | .indexLt a b => decide (e.get a<e.get b)
  | .intZero r => decide (r.eval x e=0)
  | .intNeg r => decide (r.eval x e<0)
  | .colorEq a b c d => decide (tableColor cert (e.get a) (e.get b)=tableColor cert (e.get c) (e.get d))
  | .and l r => l.eval x cert e && r.eval x cert e
  | .or l r => l.eval x cert e || r.eval x cert e
  | .not b => !(b.eval x cert e)

/-- The following are fixed, finite syntax values, not callbacks. -/
def pointEqual (a b : Slot) : BoolExpr :=
  .and (.intZero (RatExpr.sub (.coord a .x) (.coord b .x)).compile.1)
       (.intZero (RatExpr.sub (.coord a .y) (.coord b .y)).compile.1)

def pairBody : BoolExpr := .or (.indexEq .first .second) (.not (pointEqual .first .second))

def tripleBody : BoolExpr :=
  .or (.indexEq .first .second) (.or (.indexEq .first .third) (.or (.indexEq .second .third)
    (.not (.intZero (orientation .first .second .third).compile.1))))

def crossBody : BoolExpr :=
  .and (.indexLt .first .second) (.and (.indexLt .third .fourth)
    (.and (.and (.intNeg (RatExpr.mul (orientation .first .second .third) (orientation .first .second .fourth)).compile.1)
                (.intNeg (RatExpr.mul (orientation .third .fourth .first) (orientation .third .fourth .second)).compile.1))
      (.colorEq .first .second .third .fourth)))

theorem pointEqual_correct (x : Input) (cert : Certificate) (e : Env) (a b : Slot) :
    (pointEqual a b).eval x cert e = true ↔ pointAt x e a=pointAt x e b := by
  simp only [pointEqual,BoolExpr.eval,Bool.and_eq_true,decide_eq_true_eq,
    RatExpr.num_eq_zero,RatExpr.eval,coordAt,sub_eq_zero]
  exact Prod.ext_iff.symm

theorem pairBody_correct (x : Input) (cert : Certificate) (e : Env) :
    pairBody.eval x cert e = true ↔ e.a=e.b ∨ pointAt x e .first≠pointAt x e .second := by
  simp only [pairBody,BoolExpr.eval,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    decide_eq_true_eq]
  simp only [pointEqual_correct,Env.get]

theorem tripleBody_correct (x : Input) (cert : Certificate) (e : Env) :
    tripleBody.eval x cert e = true ↔ e.a=e.b ∨ e.a=e.c ∨ e.b=e.c ∨
      orient (pointAt x e .first) (pointAt x e .second) (pointAt x e .third)≠0 := by
  simp only [tripleBody,BoolExpr.eval,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    decide_eq_true_eq]
  simp only [RatExpr.num_eq_zero,orientation_eval,Env.get]

theorem crossBody_correct (x : Input) (cert : Certificate) (e : Env) :
    crossBody.eval x cert e = true ↔ e.a<e.b ∧ e.c<e.d ∧
      ProperCross (pointAt x e .first) (pointAt x e .second) (pointAt x e .third) (pointAt x e .fourth) ∧
        tableColor cert e.a e.b=tableColor cert e.c e.d := by
  simp only [crossBody,BoolExpr.eval,Bool.and_eq_true,decide_eq_true_eq]
  simp only [RatExpr.num_lt_zero,RatExpr.eval,orientation_eval,Env.get,ProperCross]

/-- Programs are closed finite trees.  All loops are bounded by the explicit
input length.  The counter comparison is against the signed input threshold. -/
inductive Code where
  | shape
  | allPairs (body : BoolExpr)
  | allTriples (body : BoolExpr)
  | countQuadruplesLE (body : BoolExpr)
  | and (left right : Code)
  deriving Repr

def Code.eval (x : Input) (c : Certificate) : Code → Bool
  | .shape => certificateShape x.points.length c
  | .allPairs b => allLoop x.points.length (fun i => allLoop x.points.length
      (fun j => b.eval x c ⟨i.val,j.val,0,0⟩))
  | .allTriples b => allLoop x.points.length (fun i => allLoop x.points.length
      (fun j => allLoop x.points.length (fun k => b.eval x c ⟨i.val,j.val,k.val,0⟩)))
  | .countQuadruplesLE b => decide ((sumLoop x.points.length (fun i => sumLoop x.points.length
      (fun j => sumLoop x.points.length (fun k => sumLoop x.points.length
        (fun l => if b.eval x c ⟨i.val,j.val,k.val,l.val⟩ then 1 else 0)))) : ℤ) ≤ 2*x.threshold)
  | .and l r => l.eval x c && r.eval x c

def verifier : Code :=
  .and (.and .shape (.and (.allPairs pairBody) (.allTriples tripleBody)))
    (.countQuadruplesLE crossBody)

theorem pairBody_fin (x : Input) (cert : Certificate) (i j : Fin x.points.length) :
    pairBody.eval x cert ⟨i.val,j.val,0,0⟩ = pairTest (coordinates x) i j := by
  apply Bool.eq_iff_iff.mpr
  rw [pairBody_correct]
  simp [pairTest,pointAt,Env.get,coordinates,Fin.ext_iff]

theorem tripleBody_fin (x : Input) (cert : Certificate) (i j k : Fin x.points.length) :
    tripleBody.eval x cert ⟨i.val,j.val,k.val,0⟩ = tripleTest (coordinates x) i j k := by
  apply Bool.eq_iff_iff.mpr
  rw [tripleBody_correct]
  simp [tripleTest,pointAt,Env.get,coordinates,Fin.ext_iff]

theorem crossBody_fin (x : Input) (cert : Certificate) (i j k l : Fin x.points.length) :
    (if crossBody.eval x cert ⟨i.val,j.val,k.val,l.val⟩ then 1 else 0) =
      crossTest (coordinates x) cert i j k l := by
  simp only [crossTest]
  have hc := crossBody_correct x cert (⟨i.val,j.val,k.val,l.val⟩ : Env)
  simp [pointAt,Env.get] at hc
  simp only [coordinates,Fin.lt_def,List.get_eq_getElem]
  exact if_congr hc rfl rfl

/-- The single closed program has exactly the semantics of the previously
verified, all-inputs certificate checker. -/
theorem verifier_eval (x : Input) (c : Certificate) :
    verifier.eval x c = verify x c := by
  apply Bool.eq_iff_iff.mpr
  simp only [verifier,Code.eval,verify,Bool.and_eq_true,decide_eq_true_eq]
  simp only [pairBody_fin,tripleBody_fin,crossBody_fin,legalCheck,doubledCount,Bool.and_eq_true]

/-- Closed-program semantic soundness and completeness for the original free
complete-graph threshold predicate, over every explicit rational input. -/
theorem verifier_accepts_iff (x : Input) :
    (∃c : Certificate, verifier.eval x c=true) ↔ Legal (coordinates x) ∧
      ∃chi : Inner x.points.length → Bool,
        CompleteInput.plainEnergy (coordinates x) chi ≤ (x.threshold:ℝ) := by
  simp only [verifier_eval,accepts_iff]

end Q4.Candidate.DecisionVerifier.Program

#print axioms Q4.Candidate.DecisionVerifier.Program.RatExpr.compile_correct
#print axioms Q4.Candidate.DecisionVerifier.Program.RatExpr.num_lt_zero
#print axioms Q4.Candidate.DecisionVerifier.Program.verifier_eval
#print axioms Q4.Candidate.DecisionVerifier.Program.verifier_accepts_iff
