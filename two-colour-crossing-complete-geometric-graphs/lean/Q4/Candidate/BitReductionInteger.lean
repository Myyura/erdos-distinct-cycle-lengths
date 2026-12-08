import Q4.Candidate.BitReductionResources
import Q4.Candidate.BitReductionCorrectness

/-! The final integer-coordinate program and a single polynomial controlling
its actual execution, coordinate words and signed output threshold. -/
namespace Q4.Candidate.BitReduction
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.IntegerCoordinateBits
open Q4.Candidate.ConvexBackground Q4.Candidate.PolynomialBudget
open Q4.Candidate.ConstructionParameterBounds
attribute [local irreducible] run integerize runBudget thresholdWidth
attribute [local irreducible] ConstructionGlobalBudgets.outputWidth
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

structure IntegerOutput where
  points : List IntegerPoint
  threshold : SignedWord

def integerContinuation (rational : Run Output) : Run IntegerOutput :=
  let integer := integerize rational.result.points
  ⟨⟨integer.result,rational.result.threshold⟩,rational.steps+integer.steps+2⟩

theorem integerContinuation_result (rational : Run Output) :
    (integerContinuation rational).result.points=(integerize rational.result.points).result ∧
    (integerContinuation rational).result.threshold=rational.result.threshold := by
  simp [integerContinuation]

def runInteger (x : PermutationInput) (hn : 1 ≤ x.n) (k : SignedWord) : Run IntegerOutput :=
  integerContinuation (run x hn k)

theorem runInteger_result (x : PermutationInput) (hn : 1 ≤ x.n) (k : SignedWord) :
    (runInteger x hn k).result.points=(integerize (run x hn k).result.points).result ∧
    (runInteger x hn k).result.threshold=(run x hn k).result.threshold := by
  exact integerContinuation_result (run x hn k)

def integerBudget (N : ℕ) : ℕ := runBudget N+
  2000*(N+1)*(2*N*ConstructionGlobalBudgets.outputWidth N+2*ConstructionGlobalBudgets.outputWidth N+2)^2+2

def integerDigitBound (N : ℕ) : ℕ := (2*N+1)*ConstructionGlobalBudgets.outputWidth N+1

def integerDataBound (N : ℕ) : ℕ := N*(2*integerDigitBound N+4)+thresholdWidth N+2

def integerWholeBound (N : ℕ) : ℕ := integerBudget N+N+integerDigitBound N+thresholdWidth N+integerDataBound N+1

theorem integerBudget_formula : Formula integerBudget := by polynomial_formula
theorem integerDigitBound_formula : Formula integerDigitBound := by polynomial_formula
theorem integerDataBound_formula : Formula integerDataBound := by polynomial_formula
theorem integerWholeBound_formula : Formula integerWholeBound := by polynomial_formula

attribute [local irreducible] sourceEnvelope integerBudget integerDigitBound integerDataBound integerWholeBound

/-- Number of Boolean payload cells plus a fixed allowance for sign and
list/word separators. This is a size measure, not an unproved serializer. -/
def IntegerOutput.dataBits (o : IntegerOutput) : ℕ :=
  (o.points.map (fun p => p.1.digits.length+p.2.digits.length+4)).sum+o.threshold.width+2

theorem pointData_bound (ps : List IntegerPoint) (L : ℕ)
    (h : ∀p∈ps,p.1.digits.length ≤ L ∧ p.2.digits.length ≤ L) :
    (ps.map (fun p => p.1.digits.length+p.2.digits.length+4)).sum ≤ ps.length*(2*L+4) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith only [hp.1,hp.2,ht]

theorem integerContinuation_resources (r : Run Output) (N : ℕ)
    (hr : r.steps ≤ runBudget N ∧
      r.result.points.length ≤ N ∧
      (∀p∈r.result.points,p.Valid ∧ p.width ≤ ConstructionGlobalBudgets.outputWidth N) ∧
      r.result.threshold.width ≤ thresholdWidth N) :
    (integerContinuation r).steps ≤ integerBudget N ∧
    (integerContinuation r).result.points.length ≤ N ∧
    (∀p∈(integerContinuation r).result.points,
      p.1.digits.length ≤ integerDigitBound N ∧ p.2.digits.length ≤ integerDigitBound N) ∧
    (integerContinuation r).result.threshold.width ≤ thresholdWidth N ∧
    (integerContinuation r).result.dataBits ≤ integerDataBound N := by
  let ps := r.result.points
  have hi := integerize_resources ps (ConstructionGlobalBudgets.outputWidth N) (fun p hp => (hr.2.2.1 p hp).2)
  have hlen : (integerContinuation r).result.points.length ≤ N := hi.1.le.trans hr.2.1
  have hw : ∀p∈(integerContinuation r).result.points,
      p.1.digits.length ≤ integerDigitBound N ∧ p.2.digits.length ≤ integerDigitBound N := by
    intro p hp
    have hh := hi.2.1 p hp
    have hb : (2*ps.length+1)*ConstructionGlobalBudgets.outputWidth N+1 ≤ integerDigitBound N := by
      unfold integerDigitBound
      gcongr
      exact hr.2.1
    exact ⟨hh.1.trans hb,hh.2.trans hb⟩
  have hsteps := hi.2.2.trans (show
      2000*(ps.length+1)*(2*ps.length*ConstructionGlobalBudgets.outputWidth N+2*ConstructionGlobalBudgets.outputWidth N+2)^2 ≤ 
      2000*(N+1)*(2*N*ConstructionGlobalBudgets.outputWidth N+2*ConstructionGlobalBudgets.outputWidth N+2)^2 by
      gcongr <;> exact hr.2.1)
  refine ⟨?_,hlen,hw,hr.2.2.2,?_⟩
  · change r.steps+(integerize ps).steps+2 ≤ _
    unfold integerBudget
    omega
  · have hd := pointData_bound (integerContinuation r).result.points (integerDigitBound N) hw
    have hd' := hd.trans (Nat.mul_le_mul_right _ hlen)
    have ht : (integerContinuation r).result.threshold.width ≤ thresholdWidth N := hr.2.2.2
    unfold IntegerOutput.dataBits integerDataBound
    omega

theorem runInteger_resources (x : PermutationInput) (hn : 1 ≤ x.n) (k : SignedWord) (N : ℕ)
    (hr : (run x hn k).steps ≤ runBudget N ∧
      (run x hn k).result.points.length ≤ N ∧
      (∀p∈(run x hn k).result.points,p.Valid ∧ p.width ≤ ConstructionGlobalBudgets.outputWidth N) ∧
      (run x hn k).result.threshold.width ≤ thresholdWidth N) :
    (runInteger x hn k).steps ≤ integerBudget N ∧
    (runInteger x hn k).result.points.length ≤ N ∧
    (∀p∈(runInteger x hn k).result.points,
      p.1.digits.length ≤ integerDigitBound N ∧ p.2.digits.length ≤ integerDigitBound N) ∧
    (runInteger x hn k).result.threshold.width ≤ thresholdWidth N ∧
    (runInteger x hn k).result.dataBits ≤ integerDataBound N :=
  integerContinuation_resources (run x hn k) N hr

theorem integer_reduction_polynomial (hconvex : ∀m,ConvexOptimum m (knownZ m)) :
    ∃p : Polynomial ℕ, ∀(x : PermutationInput) (hn : 1 ≤ x.n) (k : SignedWord),
      let L := x.n+k.width+2
      (runInteger x hn k).steps ≤ p.eval L ∧
      (runInteger x hn k).result.points.length ≤ p.eval L ∧
      (∀z∈(runInteger x hn k).result.points,
        z.1.digits.length ≤ p.eval L ∧ z.2.digits.length ≤ p.eval L) ∧
      (runInteger x hn k).result.threshold.width ≤ p.eval L ∧
      (runInteger x hn k).result.dataBits ≤ p.eval L := by
  obtain ⟨p,hp⟩ := (integerWholeBound_formula.compose ConstructionPolynomialBudgets.source_formula).polynomial
  refine ⟨p,?_⟩
  intro x hn k
  dsimp only
  rw [hp]
  let N := sourceEnvelope (x.n+k.width+2)
  have hr := runInteger_resources x hn k N (run_source_resources x hn k hconvex)
  have hs : integerBudget N ≤ integerWholeBound N := by unfold integerWholeBound; omega
  have hl : N ≤ integerWholeBound N := by unfold integerWholeBound; omega
  have hw : integerDigitBound N ≤ integerWholeBound N := by unfold integerWholeBound; omega
  have ht : thresholdWidth N ≤ integerWholeBound N := by unfold integerWholeBound; omega
  have hd : integerDataBound N ≤ integerWholeBound N := by unfold integerWholeBound; omega
  exact ⟨hr.1.trans hs,hr.2.1.trans hl,
    fun z hz => ⟨(hr.2.2.1 z hz).1.trans hw,(hr.2.2.1 z hz).2.trans hw⟩,
    hr.2.2.2.1.trans ht,hr.2.2.2.2.trans hd⟩

#print axioms integerContinuation_result
#print axioms runInteger_result
#print axioms integerBudget_formula
#print axioms integerDigitBound_formula
#print axioms integerDataBound_formula
#print axioms integerWholeBound_formula
#print axioms pointData_bound
#print axioms integerContinuation_resources
#print axioms runInteger_resources
#print axioms integer_reduction_polynomial
end Q4.Candidate.BitReduction
