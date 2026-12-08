import Q4.Candidate.ConstructionBitBaselineResources
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! An explicit polynomial witness for the complete point-table to baseline
runtime. This is a polynomial identity for the already proved recursive bit
cost, not a freely supplied cost annotation. -/
namespace Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.CompleteDrawing
open Q4.Candidate.ProposedPalette

namespace BudgetPolynomial
variable {R : Type*} [Semiring R]
def loop (n k : R) : R := 100*(n+1)^2*(k+1)
def pair (n k : R) : R := loop n (loop n k)
def inner (n k : R) : R := pair n (k+2*n+2)
def join (k : R) : R := 100*(k+1)
def mul (k : R) : R := 2000*(k+1)^2
def cross (l : R) : R := 400000*(16*l+12)^2
def canonical (n : R) : R := 10000000*(n+2)^4
def field (n l : R) : R := pair n (4*n+cross l+canonical n+15)
def fan (n l : R) : R := 100*(field n l+1)
def table (n l : R) : R := (n+1)^2*(fan n l+10)
def grid (n a c t : R) : R := join (2*pair n (pair n (a+2*c+2*t+4*n+10)))
def phase (n a c t : R) : R :=
  let g := grid n a (c+4*n+6) t
  join (g+pair n (join (1+join (g+(g+1)))))
def fanTwice (n a t : R) : R := pair n (pair n (a+(t+t)+1))
def unary (n a r t : R) : R := join (inner n (a+r+2)+pair n (a+(1+t)+1))
def core (n a r t : R) : R :=
  let cc := inner n (inner n (a+2*r+2))
  let ct := inner n (pair n (a+(1+t)+1)+r+2)
  let free := inner n (join (unary n a r t+unary n a r t)+r+2)
  join (join (cc+join ct)+join free)
def half (n : R) : R := loop n 1+n+2
def known (n : R) : R :=
  let h := half n
  mul (mul (mul (h+h)+h)+h)+5
def withFans (n a r c t : R) : R :=
  let p := join (join (phase n a c t))
  let f := join (fanTwice n a t)
  let v := join (core n a r t)
  let k := known n
  join (join (join (join (p+f)+k)+v)+k)
def total (n l : R) : R :=
  withFans n (4*n+cross l+11) (4*n+8) (canonical n) (2*n+3)+table n l+1
end BudgetPolynomial

theorem baselineBudget_eq_polynomial_formula (N L : ℕ) :
    baselineBudget N L=BudgetPolynomial.total N L := rfl

noncomputable def baselinePolynomial : Polynomial ℕ := BudgetPolynomial.total Polynomial.X Polynomial.X

theorem baselinePolynomial_eval (n : ℕ) :
    baselinePolynomial.eval n=baselineBudget n n := by
  rw [baselineBudget_eq_polynomial_formula]
  simp only [baselinePolynomial,BudgetPolynomial.total,BudgetPolynomial.withFans,
    BudgetPolynomial.phase,BudgetPolynomial.grid,BudgetPolynomial.fanTwice,
    BudgetPolynomial.core,BudgetPolynomial.unary,BudgetPolynomial.known,BudgetPolynomial.half,
    BudgetPolynomial.table,BudgetPolynomial.fan,BudgetPolynomial.field,BudgetPolynomial.cross,
    BudgetPolynomial.canonical,BudgetPolynomial.inner,BudgetPolynomial.pair,BudgetPolynomial.loop,
    BudgetPolynomial.join,BudgetPolynomial.mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_one,Polynomial.eval_X]

theorem baselineBudget_mono {N L M K : ℕ} (hn : N≤M) (hl : L≤K) :
    baselineBudget N L≤baselineBudget M K := by
  simp only [baselineBudget_eq_polynomial_formula,BudgetPolynomial.total,BudgetPolynomial.withFans,
    BudgetPolynomial.phase,BudgetPolynomial.grid,BudgetPolynomial.fanTwice,
    BudgetPolynomial.core,BudgetPolynomial.unary,BudgetPolynomial.known,BudgetPolynomial.half,
    BudgetPolynomial.table,BudgetPolynomial.fan,BudgetPolynomial.field,BudgetPolynomial.cross,
    BudgetPolynomial.canonical,BudgetPolynomial.inner,BudgetPolynomial.pair,BudgetPolynomial.loop,
    BudgetPolynomial.join,BudgetPolynomial.mul]
  gcongr

/-- The whole evaluator's output storage and actual bit-step count are bounded
by one fixed natural-coefficient polynomial of N+L. Unary count parameters and
all table lengths are bounded by N; each coordinate word is bounded by L. -/
theorem baselineRun_polynomial {O B P S : ℕ} (s : PointStore) (sites : List (Site S))
    (D N L : ℕ) (hO : O≤N) (hB : B≤N) (hP : P≤N) (hS : S≤N) (hD : D≤N)
    (hs : s.length≤N) (hsite : sites.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=P)) (hw : s.Width (O:=O) (B:=B) (P:=P) L) :
    Bounded (baselineRun O B P s sites D) (baselinePolynomial.eval (N+L)) := by
  rw [baselinePolynomial_eval]
  exact (baselineRun_resources s sites D N L hO hB hP hS hD hs hsite hL hv hw).mono
    (baselineBudget_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _))

end Q4.Candidate.ConstructionBitBaseline

#print axioms Q4.Candidate.ConstructionBitBaseline.baselinePolynomial_eval
#print axioms Q4.Candidate.ConstructionBitBaseline.baselineRun_polynomial
