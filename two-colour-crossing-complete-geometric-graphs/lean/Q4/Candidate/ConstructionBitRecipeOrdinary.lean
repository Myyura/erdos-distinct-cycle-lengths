import Q4.Candidate.ConstructionBitRecipeArithmetic

/-! The ordinary multiplicities are computed by a fixed expression followed
by binary ceil and natural clamping, for signed targets and response weights. -/
namespace Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.RawRatExpression
open Q4.Candidate.ConstructionBitBaselineThreshold Q4.Candidate.GeometryExpression

set_option maxHeartbeats 1000000

def ordinaryCode (left : Bool) : Expr :=
  .app .div
    (if left then .app .sub (.app .add (.input 0) (.app .mul (.input 2) (.input 1)))
      (.app .sub (.input 3) (.input 4))
     else .app .add (.input 0) (.app .mul (.input 2) (.input 1))) (.input 5)

def ordinaryEnv (A T beta alpha : SignedWord) (j R : Word) : Run (List RawRat) :=
  let a := integerRaw A
  let t := integerRaw T
  let b := integerRaw beta
  let w := integerRaw alpha
  ⟨[a.result,t.result,naturalRaw j,b.result,naturalRaw R,w.result],a.steps+t.steps+b.steps+w.steps+10⟩

def ordinaryRun (left : Bool) (A T beta alpha : SignedWord) (j R : Word) : Run Word :=
  let env := ordinaryEnv A T beta alpha j R
  let target := eval env.result (ordinaryCode left)
  let count := ceilRaw target.result
  ⟨count.result,env.steps+target.steps+count.steps+1⟩

theorem ordinaryEnv_valid (A T beta alpha : SignedWord) (j R : Word) :
    ∀x∈(ordinaryEnv A T beta alpha j R).result,x.Valid := by
  intro x hx
  simp only [ordinaryEnv,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact integerRaw_valid A
  · exact integerRaw_valid T
  · exact naturalRaw_valid j
  · exact integerRaw_valid beta
  · exact naturalRaw_valid R
  · exact integerRaw_valid alpha

theorem ordinaryEnv_width (A T beta alpha : SignedWord) (j R : Word) (L : ℕ) (hL : 1≤L)
    (hA : A.width≤L) (hT : T.width≤L) (hb : beta.width≤L) (ha : alpha.width≤L)
    (hj : j.length≤L) (hR : R.length≤L) :
    ∀x∈(ordinaryEnv A T beta alpha j R).result,x.width≤L := by
  intro x hx
  simp only [ordinaryEnv,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (integerRaw_width A).trans (max_le hA hL)
  · exact (integerRaw_width T).trans (max_le hT hL)
  · exact max_le hj hL
  · exact (integerRaw_width beta).trans (max_le hb hL)
  · exact max_le hR hL
  · exact (integerRaw_width alpha).trans (max_le ha hL)

theorem ordinaryCode_semantics (left : Bool) (A T beta alpha : SignedWord) (j R : Word) :
    semantics (ordinaryEnv A T beta alpha j R).result (ordinaryCode left)=
      ((A.decode:ℚ)+(value j:ℚ)*T.decode-(if left then (beta.decode:ℚ)-value R else 0))/alpha.decode := by
  cases left <;> simp [ordinaryCode,ordinaryEnv,semantics,Op.eval,integerRaw_decode,naturalRaw_decode]

theorem ordinaryCode_budget (left : Bool) (L : ℕ) : budget L (ordinaryCode left)≤6*L+3 := by
  cases left <;> simp only [ordinaryCode,Bool.false_eq_true,ite_false,ite_true,budget,Op.budget] <;> omega

theorem ordinaryCode_nodes (left : Bool) : nodes (ordinaryCode left)≤11 := by
  cases left <;> decide

theorem ordinaryRun_value (left : Bool) (A T beta alpha : SignedWord) (j R : Word) :
    value (ordinaryRun left A T beta alpha j R).result=
      PaletteForcing.multiplicity
        ((A.decode:ℚ)+(value j:ℚ)*T.decode-(if left then (beta.decode:ℚ)-value R else 0)) alpha.decode := by
  have hv := ordinaryEnv_valid A T beta alpha j R
  simp only [ordinaryRun]
  rw [ceilRaw_value _ (eval_valid _ hv _),eval_correct _ hv,ordinaryCode_semantics]
  rfl

theorem ordinaryRun_resources (left : Bool) (A T beta alpha : SignedWord) (j R : Word) (L : ℕ) (hL : 1≤L)
    (hA : A.width≤L) (hT : T.width≤L) (hb : beta.width≤L) (ha : alpha.width≤L)
    (hj : j.length≤L) (hR : R.length≤L) :
    (ordinaryRun left A T beta alpha j R).result.length≤6*L+5 ∧
    (ordinaryRun left A T beta alpha j R).steps≤100000*(6*L+12)^2 := by
  let env := ordinaryEnv A T beta alpha j R
  let target := eval env.result (ordinaryCode left)
  have hv := ordinaryEnv_valid A T beta alpha j R
  have hw := ordinaryEnv_width A T beta alpha j R L hL hA hT hb ha hj hR
  have hc := ordinaryCode_budget left L
  have hn := ordinaryCode_nodes left
  have ht : target.result.width≤6*L+3 := (eval_width env.result L hL hv hw _).trans hc
  have hs0 := eval_steps env.result L hL hv hw (ordinaryCode left)
  have hlen : env.result.length=6 := rfl
  rw [hlen] at hs0
  have hs : target.steps≤55000*(6*L+10)^2 := hs0.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  have hl := ceilRaw_length target.result
  have hs' := ceilRaw_steps target.result
  have hs'' : (ceilRaw target.result).steps≤2000*(6*L+5)^2 := hs'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have h1 := integerRaw_steps A
  have h2 := integerRaw_steps T
  have h3 := integerRaw_steps beta
  have h4 := integerRaw_steps alpha
  change (ceilRaw target.result).result.length≤_ ∧ env.steps+target.steps+(ceilRaw target.result).steps+1≤_
  constructor
  · omega
  · simp only [env,ordinaryEnv]
    nlinarith

#print axioms ordinaryRun_value
#print axioms ordinaryRun_resources
#print axioms ordinaryCode_budget
#print axioms ordinaryCode_nodes
end Q4.Candidate.ConstructionBitRecipe
