import Q4.Candidate.ConstructionBitGeometryPrototypeResources
import Q4.Candidate.ConstructionBitRecipeFieldsTable

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitGeometry Q4.Candidate.EncodedReduction
open Q4.Candidate.OriginalVertexLayout

/-- Actual binary starts of the early and physical-late blocks of source j. -/
def blockStartsRun (ws : List Word) (n q S W D j : ℕ) : Run (Word×Word) :=
  let sw := unaryWord S
  let ww := unaryWord W
  let dw := unaryWord D
  let jw := unaryWord j
  let p := partner ws n q j
  let e := canonicalMultiply jw.result ww.result
  let front := canonicalMultiply sw.result ww.result
  let off := add front.result dw.result
  let late := canonicalMultiply p.result ww.result
  let out := add off.result late.result
  ⟨(e.result,out.result),sw.steps+ww.steps+dw.steps+jw.steps+p.steps+e.steps+
    front.steps+off.steps+late.steps+out.steps+11⟩

theorem blockStartsRun_value (ws : List Word) (n q S W D j : ℕ) :
    value (blockStartsRun ws n q S W D j).result.1=j*W ∧
    value (blockStartsRun ws n q S W D j).result.2=S*W+D+value (partner ws n q j).result*W := by
  simp only [blockStartsRun,canonicalMultiply_value,add_value,unaryWord_value,and_self]

theorem blockStartsRun_source (x : PermutationInput) (q W D : ℕ) (hq : 0<q) (j : Fin (x.n*q)) :
    value (blockStartsRun (sourceWords x).result x.n q (x.n*q) W D j.val).result.1=j.val*W ∧
    value (blockStartsRun (sourceWords x).result x.n q (x.n*q) W D j.val).result.2=
      (x.n*q)*W+D+(latePhysical x.permutation j).val*W := by
  simpa only [partner_value x q hq j] using blockStartsRun_value (sourceWords x).result x.n q (x.n*q) W D j.val

def blockStartsBudget (N : ℕ) : ℕ := 100000*(N+2)^3

theorem blockStartsRun_resources (ws : List Word) (n q S W D j N : ℕ)
    (hn : n≤N) (hq : q≤N) (hS : S≤N) (hW : W≤N) (hD : D≤N) (hj : j≤N)
    (hlen : ws.length≤N) (hws : ∀w∈ws,w.length≤N+1) :
    (blockStartsRun ws n q S W D j).result.1.length≤5*(N+1) ∧
    (blockStartsRun ws n q S W D j).result.2.length≤5*(N+1) ∧
    (blockStartsRun ws n q S W D j).steps≤blockStartsBudget N := by
  let sw := unaryWord S
  let ww := unaryWord W
  let dw := unaryWord D
  let jw := unaryWord j
  let p := partner ws n q j
  let e := canonicalMultiply jw.result ww.result
  let front := canonicalMultiply sw.result ww.result
  let off := add front.result dw.result
  let late := canonicalMultiply p.result ww.result
  let out := add off.result late.result
  have hsw : sw.result.length≤N+1 := (unaryWord_length S).trans (by omega)
  have hww : ww.result.length≤N+1 := (unaryWord_length W).trans (by omega)
  have hdw : dw.result.length≤N+1 := (unaryWord_length D).trans (by omega)
  have hjw : jw.result.length≤N+1 := (unaryWord_length j).trans (by omega)
  have hp := partner_resources ws n q j (N+1) (by omega) (by omega) (by omega) (by omega) hws
  have hpw : p.result.length≤3*(N+1) := hp.1.trans (by omega)
  have he : e.result.length≤2*(N+1) := (canonicalMultiply_length _ _).trans (by omega)
  have hf : front.result.length≤2*(N+1) := (canonicalMultiply_length _ _).trans (by omega)
  have hl : late.result.length≤4*(N+1) := (canonicalMultiply_length _ _).trans (by omega)
  have ho : off.result.length≤3*(N+1) := (add_length _ _).trans (by omega)
  have hout : out.result.length≤5*(N+1) := (add_length _ _).trans (by omega)
  refine ⟨he.trans (by omega),hout,?_⟩
  have cs : sw.steps≤30*(N+1)^2 := (unaryWord_steps S).trans (by gcongr)
  have cw : ww.steps≤30*(N+1)^2 := (unaryWord_steps W).trans (by gcongr)
  have cd : dw.steps≤30*(N+1)^2 := (unaryWord_steps D).trans (by gcongr)
  have cj : jw.steps≤30*(N+1)^2 := (unaryWord_steps j).trans (by gcongr)
  have cp : p.steps≤2000*(N+1)*(N+2)^2 := hp.2.trans (by dsimp [partnerCost]; gcongr)
  have ce : e.steps≤50*(2*(N+1)+1)^2 := by
    simpa only [two_mul] using canonicalMultiply_steps_uniform jw.result ww.result (N+1) (N+1) hjw hww
  have cf : front.steps≤50*(2*(N+1)+1)^2 := by
    simpa only [two_mul] using canonicalMultiply_steps_uniform sw.result ww.result (N+1) (N+1) hsw hww
  have cl : late.steps≤50*(4*(N+1)+1)^2 := by
    have h := canonicalMultiply_steps_uniform p.result ww.result (3*(N+1)) (N+1) hpw hww
    convert h using 1; ring
  have co : off.steps≤10*(3*(N+1))+3 := (add_steps _ _).trans (by omega)
  have cout : out.steps≤10*(7*(N+1))+3 := (add_steps _ _).trans (by omega)
  change sw.steps+ww.steps+dw.steps+jw.steps+p.steps+e.steps+front.steps+off.steps+late.steps+out.steps+11≤_
  dsimp only [blockStartsBudget]
  nlinarith only [cs,cw,cd,cj,cp,ce,cf,cl,co,cout,Nat.zero_le N]

def inBlockRun (start width y : Word) : Run Bool :=
  let finish := add start width
  let lo := BinaryWordArithmetic.compare y start
  let hi := BinaryWordArithmetic.compare y finish.result
  ⟨!lo.result.1 && hi.result.1,finish.steps+lo.steps+hi.steps+4⟩

theorem inBlockRun_correct (start width y : Word) :
    (inBlockRun start width y).result=true ↔ value start≤value y ∧ value y<value start+value width := by
  have hl := (compare_correct y start).1
  have hh := (compare_correct y (add start width).result).1
  simp only [add_value] at hh
  simp only [inBlockRun,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,hh]
  exact and_congr ((not_congr hl).trans not_lt) Iff.rfl

theorem inBlockRun_steps (start width y : Word) (K : ℕ)
    (hs : start.length≤K) (hw : width.length≤K) (hy : y.length≤K) :
    (inBlockRun start width y).steps≤100*(K+1) := by
  have hf := add_steps start width
  have wf := add_length start width
  have hl := compare_steps y start
  have hh := compare_steps y (add start width).result
  dsimp only [inBlockRun]
  omega

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.blockStartsRun_source
#print axioms Q4.Candidate.ConstructionBitRecipeFields.blockStartsRun_resources
#print axioms Q4.Candidate.ConstructionBitRecipeFields.inBlockRun_correct
