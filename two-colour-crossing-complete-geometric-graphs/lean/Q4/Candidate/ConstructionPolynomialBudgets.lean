import Q4.Candidate.PolynomialBudget
import Q4.Candidate.ConstructionBitGeometryHeader
import Q4.Candidate.ConstructionBitThreshold
import Q4.Candidate.ConstructionBitPlacement
import Q4.Candidate.ConstructionBitRecipeFieldsTable
import Q4.Candidate.ConstructionGlobalBudgets

/-! Algebraic certificates that the concrete stage bounds are fixed
nonnegative polynomials. They compose widths and operation counts, rather
than treating arithmetic on unbounded integers as unit cost. -/
namespace Q4.Candidate.ConstructionPolynomialBudgets
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Q4.Candidate.PolynomialBudget Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.ConstructionBitRecipeFields Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.ConstructionBitBaseline

theorem source_formula : Formula ConstructionParameterBounds.sourceEnvelope := by
  unfold ConstructionParameterBounds.sourceEnvelope
  polynomial_formula

def geometricWidth (N : ℕ) : ℕ :=
  pointWidth (headerBaseInput N N N N N)+prototypeWidth (headerPrototypeInput N N N N N)+1

theorem geometricWidth_formula : Formula geometricWidth := by
  unfold geometricWidth pointWidth parameterWidth flatWidth prototypeWidth headerBaseInput headerPrototypeInput
    scaleWidth muWidth scaleInput meshWidth
  polynomial_formula

theorem header_formula : Formula (fun N => headerBudget N N N N N) := by
  unfold headerBudget headerBaseInput headerPrototypeInput scalesBudget scaleWidth muWidth scaleInput
    meshBudget meshCost meshWidth spacingBudget baseBudget pointCost parameterCost selectionCost flatCost
    pointWidth parameterWidth flatWidth tablesBudget prototypeCost partnerCost prototypeWidth
  polynomial_formula

theorem placement_formula : Formula (fun N => ConstructionBitPlacement.totalBudget N N (geometricWidth N)) := by
  unfold ConstructionBitPlacement.totalBudget RadiusBitRuntime.radiusBudget RadiusBitRuntime.radiusWidth
  polynomial_formula

theorem outputWidth_formula : Formula (fun N => ConstructionBitPlacement.outputWidth N N (geometricWidth N)) := by
  unfold ConstructionBitPlacement.outputWidth InsertionBit.coordinateWidth UniformInsertion.gridSide RadiusBitRuntime.radiusWidth
  polynomial_formula

def fieldWidth (N : ℕ) : ℕ := targetsBudget N+rowFieldsBudget N (ConstructionGlobalBudgets.geoWidth N)+2*N+1

def directoryBudget (N : ℕ) : ℕ :=
  N*(rowStepBound N (fieldWidth N) N+10*fieldWidth N+16)+
  5000*(N+N*(2*N+4)+1)*((6*N+2)+(6*((N+1)*(fieldWidth N+5))+5)+1)+3

theorem fieldWidth_formula : Formula fieldWidth := by polynomial_formula
theorem directoryBudget_formula : Formula directoryBudget := by polynomial_formula
theorem globalGeoWidth_formula : Formula ConstructionGlobalBudgets.geoWidth := by polynomial_formula
theorem globalGeoBudget_formula : Formula ConstructionGlobalBudgets.geoBudget := by polynomial_formula
theorem globalPlacement_formula : Formula ConstructionGlobalBudgets.placementBudget := by polynomial_formula
theorem globalOutputWidth_formula : Formula ConstructionGlobalBudgets.outputWidth := by polynomial_formula
theorem threshold_formula : Formula (fun N =>
    ConstructionBitThreshold.totalBudget N (ConstructionGlobalBudgets.outputWidth N) N) := by polynomial_formula
theorem thresholdWidth_formula : Formula (fun N =>
    39*ConstructionBitThreshold.wordBudget N (ConstructionGlobalBudgets.outputWidth N) N+23) := by polynomial_formula

theorem fieldsBound_mono {L K : ℕ} {f : FieldRow} (h : FieldsBound L f) (hLK : L≤K) : FieldsBound K f :=
  ⟨h.1.trans hLK,h.2.1.trans hLK,h.2.2.1.trans hLK,h.2.2.2.1.trans hLK,
    h.2.2.2.2.1.trans hLK,fun w hw => (h.2.2.2.2.2.1 w hw).trans hLK,
    fun w hw => (h.2.2.2.2.2.2 w hw).trans hLK⟩

theorem directory_resources (A T : BinaryWordArithmetic.SignedWord) (gaps N : ℕ) (fields : List FieldRow)
    (hG : gaps≤N) (hlen : fields.length≤N) (hA : A.width≤targetsBudget N) (hT : T.width≤targetsBudget N)
    (hf : ∀f∈fields,FieldsBound (rowFieldsBudget N (ConstructionGlobalBudgets.geoWidth N)) f ∧
      f.weightsLeft.length≤N ∧ f.weightsRight.length≤N)
    (hP : Fintype.card (ProgramCount.Label (fieldRecipe A T fields.get gaps) gaps)≤N) :
    (orderedRecipeCatalog A T gaps fields).result.length≤N ∧
    (∀k∈(orderedRecipeCatalog A T gaps fields).result,k.width≤ConstructionGlobalBudgets.keyWidth N) ∧
    (orderedRecipeCatalog A T gaps fields).steps≤directoryBudget N := by
  have hFA : targetsBudget N≤fieldWidth N := by unfold fieldWidth; omega
  have hFR : rowFieldsBudget N (ConstructionGlobalBudgets.geoWidth N)≤fieldWidth N := by unfold fieldWidth; omega
  have h := orderedRecipeCatalog_resources A T gaps N (fieldWidth N) N N fields hG
    (by unfold fieldWidth; omega) (hA.trans hFA) (hT.trans hFA) (by unfold fieldWidth; omega)
    (fun f hm => ⟨fieldsBound_mono (hf f hm).1 hFR,(hf f hm).2⟩) hP
  refine ⟨h.1,?_,?_⟩
  · intro k hk
    exact (h.2.1 k hk).trans (by unfold ConstructionGlobalBudgets.keyWidth; omega)
  · apply h.2.2.trans
    unfold directoryBudget
    gcongr
    omega

#print axioms source_formula
#print axioms geometricWidth_formula
#print axioms header_formula
#print axioms placement_formula
#print axioms outputWidth_formula
#print axioms fieldWidth_formula
#print axioms directoryBudget_formula
#print axioms globalGeoWidth_formula
#print axioms globalGeoBudget_formula
#print axioms globalPlacement_formula
#print axioms globalOutputWidth_formula
#print axioms threshold_formula
#print axioms thresholdWidth_formula
#print axioms directory_resources
end Q4.Candidate.ConstructionPolynomialBudgets
