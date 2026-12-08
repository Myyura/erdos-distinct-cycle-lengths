import Q4.Candidate.ConstructionBitGeometryFields

/-! Single-parameter majorants for the executed geometry stages. These lemmas
only enlarge the already proved raw-operation costs; they introduce no program
leaf, oracle or assumed running-time field. -/
namespace Q4.Candidate.ConstructionGlobalBudgets
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitGeometry Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.ProgramGeometry
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def geoWidth (N : ℕ) : ℕ := headerPointWidth N N N N N
def geoBudget (N : ℕ) : ℕ := headerBudget N N N N N
def keyWidth (N : ℕ) : ℕ := 6*N+2
def placementBudget (N : ℕ) : ℕ := placeBudget N N N N N (keyWidth N) (geoWidth N)
def outputWidth (N : ℕ) : ℕ := placeWidth N N N (geoWidth N)
def flattenBudget (N : ℕ) : ℕ := 3*N+4

theorem geoWidth_positive (N : ℕ) : 1≤geoWidth N := by
  unfold geoWidth headerPointWidth
  omega

theorem headerPointWidth_bound (n q D W B N : ℕ)
    (hn : n≤N) (hq : q≤N) (hD : D≤N) (hW : W≤N) (hB : B≤N) :
    headerPointWidth n q D W B≤geoWidth N := by
  unfold geoWidth headerPointWidth headerBaseInput headerPrototypeInput pointWidth
    parameterWidth flatWidth prototypeWidth scaleWidth muWidth scaleInput meshWidth
  gcongr

theorem headerBudget_bound (n q D W B N : ℕ)
    (hn : n≤N) (hq : q≤N) (hD : D≤N) (hW : W≤N) (hB : B≤N) :
    headerBudget n q D W B≤geoBudget N := by
  unfold geoBudget headerBudget scalesBudget meshBudget meshCost spacingBudget
    headerBaseInput headerPrototypeInput baseBudget pointCost parameterCost
    selectionCost flatCost pointWidth parameterWidth flatWidth tablesBudget
    prototypeCost partnerCost prototypeWidth scaleWidth muWidth scaleInput meshWidth
  gcongr

theorem placeBudget_bound (O B P S G K L N : ℕ)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (hS : S≤N) (hG : G≤N)
    (hK : K≤keyWidth N) (hL : L≤geoWidth N) :
    placeBudget O B P S G K L≤placementBudget N := by
  unfold placementBudget placeBudget ConstructionBitPlacement.totalBudget
    RadiusBitRuntime.radiusBudget RadiusBitRuntime.radiusWidth
  gcongr

theorem placeWidth_bound (O B P L N : ℕ)
    (hO : O≤N) (hB : B≤N) (hP : P≤N) (hL : L≤geoWidth N) :
    placeWidth O B P L≤outputWidth N := by
  unfold outputWidth placeWidth ConstructionBitPlacement.outputWidth coordinateWidth
    RadiusBitRuntime.radiusWidth UniformInsertion.gridSide
  gcongr

theorem header_steps_bound (x : PermutationInput) (q D W B N : ℕ)
    (hn : x.n≤N) (hq : q≤N) (hD : D≤N) (hW : W≤N) (hB : B≤N) :
    (header x q D W B).steps≤geoBudget N :=
  (header_steps x q D W B).trans (headerBudget_bound _ _ _ _ _ _ hn hq hD hW hB)

theorem header_base_width_bound (x : PermutationInput) (q D W B N : ℕ)
    (hn : x.n≤N) (hq : q≤N) (hD : D≤N) (hW : W≤N) (hB : B≤N) :
    (∀p∈(header x q D W B).result.originals,p.width≤geoWidth N) ∧
    (∀p∈(header x q D W B).result.frames,p.width≤geoWidth N) ∧
    (header x q D W B).result.prototypes.Width (geoWidth N) := by
  have h := headerPointWidth_bound x.n q D W B N hn hq hD hW hB
  have hb : pointWidth (headerBaseInput x.n q D W B)≤geoWidth N := by
    dsimp only [headerPointWidth] at h
    omega
  have hp : prototypeWidth (headerPrototypeInput x.n q D W B)≤geoWidth N := by
    dsimp only [headerPointWidth] at h
    omega
  have hw := header_width x q D W B
  exact ⟨fun p hm => (hw.1 p hm).trans hb,fun p hm => (hw.2.1 p hm).trans hb,
    fun p hm => (hw.2.2.1 p hm).trans hp,fun p hm => (hw.2.2.2.1 p hm).trans hp,
    fun row hr p hm => (hw.2.2.2.2.1 row hr p hm).trans hp,
    fun row hr p hm => (hw.2.2.2.2.2 row hr p hm).trans hp⟩

theorem place_header_bound {O' B' P' : ℕ} (x : PermutationInput) (q D W B N : ℕ) (keys : List Key)
    (hn : x.n≤N) (hq : q≤N) (hD : D≤N) (hW : W≤N) (hB : B≤N)
    (hS : x.n*q≤N) (hO : O x.n q D W≤N) (hP : keys.length≤N)
    (hk : ∀k∈keys,k.width≤keyWidth N) :
    (place (header x q D W B).result keys).steps≤placementBudget N ∧
    (place (header x q D W B).result keys).result.Valid (O:=O') (B:=B') (P:=P') ∧
    (place (header x q D W B).result keys).result.Width (O:=O') (B:=B') (P:=P') (outputWidth N) := by
  have hL := headerPointWidth_bound x.n q D W B N hn hq hD hW hB
  have hr := place_header_resources (O':=O') (B':=B') (P':=P') x q D W B keys (keyWidth N)
    (by dsimp only [keyWidth]; omega) hk
  refine ⟨hr.1.trans (placeBudget_bound _ _ _ _ _ _ _ N hO hB hP hS (by omega) (le_refl _) hL),hr.2.1,?_⟩
  intro v
  exact (hr.2.2 v).trans (placeWidth_bound _ _ _ _ N hO hB hP hL)

theorem flatten_steps_bound (s : PointStore) (N : ℕ)
    (ho : s.originals.length≤N) (hb : s.frames.length≤N) :
    (flatten s).steps≤flattenBudget N := by
  rw [flatten_steps]
  unfold flattenBudget
  omega

#print axioms geoWidth_positive
#print axioms headerPointWidth_bound
#print axioms headerBudget_bound
#print axioms placeBudget_bound
#print axioms placeWidth_bound
#print axioms header_steps_bound
#print axioms header_base_width_bound
#print axioms place_header_bound
#print axioms flatten_steps_bound
end Q4.Candidate.ConstructionGlobalBudgets
