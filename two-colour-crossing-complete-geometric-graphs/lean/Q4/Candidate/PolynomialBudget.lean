import Mathlib.Algebra.Polynomial.Eval.Defs
import Q4.Candidate.ConstructionParameterBounds

/-! Small algebraic certificates used to compose the proved resource bounds.
The constructors describe only nonnegative polynomial expressions; no running
time or algorithm is postulated by this type. -/
namespace Q4.Candidate.PolynomialBudget

inductive Formula : (ℕ→ℕ)→Prop
  | constant (c : ℕ) : Formula (fun _ => c)
  | input : Formula id
  | add {f g : ℕ→ℕ} : Formula f → Formula g → Formula (fun n => f n+g n)
  | mul {f g : ℕ→ℕ} : Formula f → Formula g → Formula (fun n => f n*g n)
  | power {f : ℕ→ℕ} : Formula f → (k : ℕ) → Formula (fun n => f n^k)
  | compose {f g : ℕ→ℕ} : Formula f → Formula g → Formula (fun n => f (g n))

theorem Formula.polynomial {f : ℕ→ℕ} (h : Formula f) :
    ∃p : Polynomial ℕ, ∀n,p.eval n=f n := by
  induction h with
  | constant c => exact ⟨Polynomial.C c,by simp⟩
  | input => exact ⟨Polynomial.X,by simp⟩
  | add hf hg ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihg
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul hf hg ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihg
    exact ⟨p*q,by simp [hp,hq]⟩
  | power hf k ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p^k,by simp [hp]⟩
  | compose hf hg ihf ihg =>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihg
    exact ⟨p.comp q,by simp [Polynomial.eval_comp,hp,hq]⟩

theorem Formula.monotone {f : ℕ→ℕ} (h : Formula f) : Monotone f := by
  induction h with
  | constant c => exact monotone_const
  | input => exact monotone_id
  | add hf hg ihf ihg => exact ihf.add ihg
  | mul hf hg ihf ihg =>
    intro a b hab
    exact Nat.mul_le_mul (ihf hab) (ihg hab)
  | power hf k ih => exact ih.pow_const k
  | compose hf hg ihf ihg => exact ihf.comp ihg

open Lean Meta Elab Tactic in
private def formulaProof : ℕ → Expr → Expr → MetaM Expr
  | 0,_,_ => throwError "polynomial expression expansion exceeded its finite recursion limit"
  | fuel+1,x,b => do
    let b ← instantiateMVars b
    if b == x then return mkConst ``Formula.input
    if !b.hasFVar then return ← mkAppM ``Formula.constant #[b]
    let name := b.getAppFn.constName?
    let args := b.getAppArgs
    if name == some ``Nat.succ && args.size == 1 then
      return ← mkAppM ``Formula.add #[← formulaProof fuel x args[0]!,
        ← mkAppM ``Formula.constant #[mkNatLit 1]]
    if args.size ≥ 2 then
      let a := args[args.size-2]!
      let c := args[args.size-1]!
      if name == some ``HAdd.hAdd || name == some ``Nat.add then
        return ← mkAppM ``Formula.add #[← formulaProof fuel x a,← formulaProof fuel x c]
      if name == some ``HMul.hMul || name == some ``Nat.mul then
        return ← mkAppM ``Formula.mul #[← formulaProof fuel x a,← formulaProof fuel x c]
      if name == some ``HPow.hPow || name == some ``Nat.pow then
        if c.hasFVar then throwError "a polynomial exponent must be constant"
        return ← mkAppM ``Formula.power #[← formulaProof fuel x a,c]
    if let .letE _ _ v body _ := b then
      return ← formulaProof fuel x (body.instantiate1 v)
    let some reduced ← delta? b | throwError "unsupported polynomial expression: {b}"
    formulaProof fuel x reduced.headBeta

/- Generate ordinary kernel-checked constructor proofs for arithmetic bounds.
No evaluation oracle or additional proof principle is used. -/
open Lean Meta Elab Tactic in
elab "polynomial_formula" : tactic => do
  let goal ← getMainGoal
  let target ← goal.getType
  unless target.isAppOfArity ``Formula 1 do throwError "expected Formula"
  let f := target.getAppArgs[0]!
  withLocalDeclD `n (mkConst ``Nat) fun x => do
    let body := (mkApp f x).headBeta
    let proof ← formulaProof 256 x body
    goal.assign proof
  replaceMainGoal []

#print axioms Formula.polynomial
#print axioms Formula.monotone
end Q4.Candidate.PolynomialBudget
