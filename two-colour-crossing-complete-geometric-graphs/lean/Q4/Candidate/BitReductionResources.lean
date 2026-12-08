import Q4.Candidate.BitReductionSemantic
import Q4.Candidate.ConstructionPolynomialBudgets

/-! Resource composition for the actual reduction program. Every bound below
is obtained from the executed stages, including cached lengths, site scans,
copy expansion, insertion, threshold arithmetic and final list appends. -/
namespace Q4.Candidate.BitReduction
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.ConstructionBitRecipeFields Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionUnaryParameters
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramGeometry
open Q4.Candidate.PolynomialBudget Q4.Candidate.ConstructionGlobalBudgets
open Q4.Candidate.RadiusBitRuntime
attribute [local irreducible] header place directory ConstructionBitThreshold.run
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def directoryBound (N : ℕ) : ℕ := geoBudget N+sourceFieldsBudget N (geoWidth N)+
  ConstructionPolynomialBudgets.directoryBudget N+3

def coreBudget (N : ℕ) : ℕ := directoryBound N+placementBudget N+
  2*N*(N+3)+N*N+2*N+N*(30*(N+1)^2+2)+sitesBudget N+
  ConstructionBitThreshold.totalBudget N (ConstructionGlobalBudgets.outputWidth N) N+flattenBudget N+20

def runBudget (N : ℕ) : ℕ := 20000*(N+1)^2+coreBudget N+1
def thresholdWidth (N : ℕ) : ℕ :=
  39*ConstructionBitThreshold.wordBudget N (ConstructionGlobalBudgets.outputWidth N) N+23

theorem directoryBound_formula : Formula directoryBound := by polynomial_formula
theorem coreBudget_formula : Formula coreBudget := by polynomial_formula
theorem runBudget_formula : Formula runBudget := by polynomial_formula
theorem thresholdWidth_formula : Formula thresholdWidth := by polynomial_formula

theorem directory_resources (x : PermutationInput) (q W D B N : ℕ) (hq : 0<q) (hW : 2≤W)
    (hn : x.n≤N) (hqn : q≤N) (hsn : x.n*q≤N) (hwn : W≤N) (hdn : D≤N)
    (hstore : O x.n q D W+B≤N)
    (hlen : (directory x q W D B hq hW).result.2.length≤N) :
    (∀k∈(directory x q W D B hq hW).result.2,k.width≤keyWidth N) ∧
    (directory x q W D B hq hW).steps≤directoryBound N := by
  let h := header x q D W B
  let f := sourceFieldsRun x q W D B hq hW h.result
  let keys := orderedRecipeCatalog f.result.A f.result.T (W-1) f.result.rows
  simp only [directory] at hlen ⊢
  have hb : B≤N := by omega
  have hwidth := headerPointWidth_bound x.n q D W B N hn hqn hdn hwn hb
  have hf := sourceFieldsRun_resources x q W D B hq hW N (geoWidth N) hn hqn hsn hwn hdn hstore
    (geoWidth_positive N) hwidth
  have hfl := sourceFieldsRun_row_lengths x q W D B hq hW
  have hcard : Fintype.card (Label (fieldRecipe f.result.A f.result.T f.result.rows.get (W-1)) (W-1))≤N := by
    rw [←orderedRecipeCatalog_card]
    exact hlen
  have hk := ConstructionPolynomialBudgets.directory_resources f.result.A f.result.T (W-1) N f.result.rows
    (by omega) (by have hh := hf.2.2.2.1; change f.result.rows.length=x.n*q at hh; omega)
    hf.1 hf.2.1 (fun r hr => ⟨hf.2.2.1 r hr,(hfl r hr).1.trans (by omega),(hfl r hr).2.trans (by omega)⟩) hcard
  have hh := header_steps_bound x q D W B N hn hqn hdn hwn hb
  refine ⟨hk.2.1,?_⟩
  have hfs : f.steps≤sourceFieldsBudget N (geoWidth N) := hf.2.2.2.2
  have hks : keys.steps≤ConstructionPolynomialBudgets.directoryBudget N := hk.2.2
  change h.steps≤geoBudget N at hh
  change h.steps+f.steps+keys.steps+3≤_
  unfold directoryBound
  omega

theorem core_resources (x : PermutationInput) (q W D B H N : ℕ) (hq : 0<q) (hW : 2≤W)
    (hEven : Even B) (d : Recipe (x.n*q)) (k : SignedWord)
    (hkeys : (directory x q W D B hq hW).result.2.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey)
    (hn : x.n≤N) (hqn : q≤N) (hsn : x.n*q≤N) (hwn : W≤N) (hdn : D≤N) (hH : H≤N)
    (hsize : O x.n q D W+B+Fintype.card (Label d (W-1))≤N) (hk : k.width≤N) :
    (core x q W D B H hq hW k).steps≤coreBudget N ∧
    (core x q W D B H hq hW k).result.points.length≤N ∧
    (∀p∈(core x q W D B H hq hW k).result.points,p.Valid ∧
      p.width≤ConstructionGlobalBudgets.outputWidth N) ∧
    (core x q W D B H hq hW k).result.threshold.width≤thresholdWidth N := by
  let dir := directory x q W D B hq hW
  let keys := dir.result.2
  let st := place (header x q D W B).result keys
  let P := Fintype.card (Label d (W-1))
  let V := O x.n q D W
  let sites := sourceSitesRun x q (x.n*q) W D V
  let threshold := ConstructionBitThreshold.run x V B P D q H st.result sites.result k
  let out := flatten st.result
  have hlen := place_lengths x q D W B hq hW hEven d keys hkeys
  have ho : V≤N := by dsimp only [V]; omega
  have hb : B≤N := by omega
  have hp : P≤N := by dsimp only [P]; omega
  have hkeyslen : keys.length≤N := hlen.2.2.2.trans_le hp
  have hd := directory_resources x q W D B N hq hW hn hqn hsn hwn hdn (by omega) hkeyslen
  have hr := place_header_bound (O':=V) (B':=B) (P':=P) x q D W B N keys hn hqn hdn hwn hb
    hsn ho hkeyslen hd.1
  have hst : st.result.length≤N := by
    change (place (header x q D W B).result keys).result.length≤N
    simp only [PointStore.length,hlen.1,hlen.2.1,hlen.2.2.1]
    exact hsize
  have hslen : sites.result.length=V := by
    exact sitesRun_length (sourceWords x).result x.n q (x.n*q) W D V
  have ht := ConstructionBitThreshold.run_resources x D q H N (ConstructionGlobalBudgets.outputWidth N) N
    st.result sites.result k hn ho hb hp hdn hsn hqn hH hst (hslen.le.trans ho)
    (by unfold ConstructionGlobalBudgets.outputWidth placeWidth; exact (geoWidth_positive N).trans (Nat.le_add_right _ _))
    hr.2.1 hr.2.2 hk
  have hflat := flatten_valid_width st.result (ConstructionGlobalBudgets.outputWidth N)
    hlen.1 hlen.2.1 hlen.2.2.1 hr.2.1 hr.2.2
  have hflatlen : out.result.length≤N := by
    simp only [out,flatten_result,List.length_append]
    exact hst
  have hflatsteps : out.steps≤flattenBudget N := flatten_steps_bound st.result N
    (hlen.1.trans_le ho) (hlen.2.1.trans_le hb)
  have hs := sourceSitesRun_steps x q (x.n*q) W D V N hn hqn hsn hwn hdn ho
  have hum : (unaryMul x.n q).steps≤N*(N+3)+1 := by rw [unaryMul_steps]; gcongr
  have hoc : (originalCount (x.n*q) D W).steps≤N*(N+3)+N+N*N+6 := by
    rw [originalCount_steps]
    gcongr
  have hplen : st.result.programs.length=P := hlen.2.2.1
  have hpl : (lengthRun st.result.programs).steps≤N+1 := by rw [lengthRun_steps,hplen]; omega
  have hdsteps : dir.steps≤directoryBound N := hd.2
  have hststeps : st.steps≤placementBudget N := hr.1
  have htsteps : threshold.steps≤ConstructionBitThreshold.totalBudget N (ConstructionGlobalBudgets.outputWidth N) N := ht.2
  have htwidth : threshold.result.width≤thresholdWidth N := ht.1
  have hsite : sites.steps≤N*(30*(N+1)^2+2)+sitesBudget N+2 := hs
  simp only [core,directory_header,lengthRun_result]
  rw [unaryMul_result]
  simp only [originalCount_result]
  change dir.steps+st.steps+(unaryMul x.n q).steps+(originalCount (x.n*q) D W).steps+
      (lengthRun st.result.programs).steps+sites.steps+
      (ConstructionBitThreshold.run x V B st.result.programs.length D q H st.result sites.result k).steps+out.steps+8≤coreBudget N ∧
    out.result.length≤N ∧ (∀p∈out.result,p.Valid ∧ p.width≤ConstructionGlobalBudgets.outputWidth N) ∧
    (ConstructionBitThreshold.run x V B st.result.programs.length D q H st.result sites.result k).result.width≤thresholdWidth N
  rw [hplen]
  refine ⟨?_,hflatlen,hflat,htwidth⟩
  change dir.steps+st.steps+(unaryMul x.n q).steps+(originalCount (x.n*q) D W).steps+
      (lengthRun st.result.programs).steps+sites.steps+threshold.steps+out.steps+8≤_
  unfold coreBudget
  rw [show 2*N*(N+3)=N*(N+3)+N*(N+3) by ring]
  omega

theorem run_resources (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) (N : ℕ)
    (hsize : EffectiveReduction.size x.n hn x.permutation≤N) (hk : k.width≤N) :
    (run x hn k).steps≤runBudget N ∧
    (run x hn k).result.points.length≤N ∧
    (∀p∈(run x hn k).result.points,p.Valid ∧ p.width≤ConstructionGlobalBudgets.outputWidth N) ∧
    (run x hn k).result.threshold.width≤thresholdWidth N := by
  let q := EffectiveReduction.copyFactor x.n
  let W := EffectiveReduction.width x.n
  let D := EffectiveReduction.dummyCount x.n
  let B := EffectiveReduction.frameCount x.n
  let H := FreezingParameters.scale (x.n*q)
  let d := EffectiveReduction.catalog x.n hn x.permutation
  have hq : 0<q := by unfold q EffectiveReduction.copyFactor; positivity
  have hW : 2≤W := EffectiveReduction.width_ge x.n hn
  have hEven : Even B := EffectiveReduction.frameCount_even x.n
  rcases ConstructionParameterBounds.all_parameters x.n hn x.permutation with
    ⟨_,hn0,hq0,hS0,hH0,hW0,hD0,hB0,hO0⟩
  have hnn : x.n≤N := hn0.trans hsize
  have hqn : q≤N := hq0.trans hsize
  have hsn : x.n*q≤N := hS0.trans hsize
  have hhn : H≤N := hH0.trans hsize
  have hwn : W≤N := hW0.trans hsize
  have hdn : D≤N := hD0.trans hsize
  have hbn : (specification x.n).frames≤N := hB0.trans hsize
  have hon : (specification x.n).originals≤N := hO0.trans hsize
  have hkeys : (directory x q W D B hq hW).result.2.map Key.decode=
      (ComputedRecipe.labels d (W-1)).map labelKey :=
    directory_keys x q W D B hn hq hW hEven (selected_dummy_gt x hn)
  have hc := core_resources x q W D B H N hq hW hEven d k hkeys
    hnn hqn hsn hwn hdn hhn hsize hk
  have hp := parameters_steps x.n N hn hbn hon
  refine ⟨?_,?_⟩
  · simp only [run,parameters_result,specification_copies,specification_width,specification_dummy,specification_frames]
    change (parameters x.n).steps+(core x q W D B H hq hW k).steps+1≤_
    have ht := hc.1
    unfold runBudget
    omega
  · rw [run_result]
    exact hc.2

def sourceRunBudget (L : ℕ) : ℕ := runBudget (ConstructionParameterBounds.sourceEnvelope L)
def sourcePointWidth (L : ℕ) : ℕ :=
  ConstructionGlobalBudgets.outputWidth (ConstructionParameterBounds.sourceEnvelope L)
def sourceThresholdWidth (L : ℕ) : ℕ := thresholdWidth (ConstructionParameterBounds.sourceEnvelope L)

theorem sourceRunBudget_formula : Formula sourceRunBudget :=
  Formula.compose (f:=runBudget) (g:=ConstructionParameterBounds.sourceEnvelope)
    runBudget_formula ConstructionPolynomialBudgets.source_formula
theorem sourcePointWidth_formula : Formula sourcePointWidth :=
  Formula.compose (f:=ConstructionGlobalBudgets.outputWidth) (g:=ConstructionParameterBounds.sourceEnvelope)
    ConstructionPolynomialBudgets.globalOutputWidth_formula ConstructionPolynomialBudgets.source_formula
theorem sourceThresholdWidth_formula : Formula sourceThresholdWidth :=
  Formula.compose (f:=thresholdWidth) (g:=ConstructionParameterBounds.sourceEnvelope)
    thresholdWidth_formula ConstructionPolynomialBudgets.source_formula

theorem run_source_resources (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord)
    (hconvex : ∀m,Q4.Candidate.ConvexBackground.ConvexOptimum m (Q4.Candidate.ConvexBackground.knownZ m)) :
    let N := ConstructionParameterBounds.sourceEnvelope (x.n+k.width+2)
    (run x hn k).steps≤runBudget N ∧
    (run x hn k).result.points.length≤N ∧
    (∀p∈(run x hn k).result.points,p.Valid ∧ p.width≤ConstructionGlobalBudgets.outputWidth N) ∧
    (run x hn k).result.threshold.width≤thresholdWidth N := by
  exact run_resources x hn k _
    (ConstructionParameterBounds.actual_size_envelope x.n hn x.permutation hconvex _ (by omega))
    ((show k.width≤x.n+k.width+2 by omega).trans (ConstructionParameterBounds.sourceEnvelope_ge _))

/-- Fixed ordinary polynomials bound the actual reduction on the explicit
source permutation and arbitrary signed binary threshold. -/
theorem run_source_polynomials : ∃t w z : Polynomial ℕ,
    ∀(x : PermutationInput) (hn : 1≤x.n) (k : SignedWord),
    (∀m,Q4.Candidate.ConvexBackground.ConvexOptimum m (Q4.Candidate.ConvexBackground.knownZ m)) →
      (run x hn k).steps≤t.eval (x.n+k.width+2) ∧
      (∀p∈(run x hn k).result.points,p.Valid ∧ p.width≤w.eval (x.n+k.width+2)) ∧
      (run x hn k).result.threshold.width≤z.eval (x.n+k.width+2) := by
  obtain ⟨t,ht⟩ := sourceRunBudget_formula.polynomial
  obtain ⟨w,hw⟩ := sourcePointWidth_formula.polynomial
  obtain ⟨z,hz⟩ := sourceThresholdWidth_formula.polynomial
  refine ⟨t,w,z,?_⟩
  intro x hn k hconvex
  have h := run_source_resources x hn k hconvex
  rw [ht,hw,hz]
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

#print axioms directoryBound_formula
#print axioms coreBudget_formula
#print axioms runBudget_formula
#print axioms thresholdWidth_formula
#print axioms directory_resources
#print axioms core_resources
#print axioms run_resources
#print axioms sourceRunBudget_formula
#print axioms sourcePointWidth_formula
#print axioms sourceThresholdWidth_formula
#print axioms run_source_resources
#print axioms run_source_polynomials
end Q4.Candidate.BitReduction
