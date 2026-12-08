import Q4.Candidate.ConstructionBitGeometryStore
import Q4.Candidate.ConstructionBitGeometryLookup

/-! The actual source-geometry front end. Its only scalar inputs are bounded
unary counts and the explicit source permutation table. All point coordinates,
macro spacings and prototype lookups execute the raw binary-word operations. -/
namespace Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitRecipe
set_option maxRecDepth 4096

structure Header where
  scales : Scales
  originals : List RawPoint
  frames : List RawPoint
  prototypes : PrototypeTables

def header (x : PermutationInput) (q D W B : ℕ) : Run Header :=
  let s := unaryMul x.n q
  let g := scales s.result D W B
  let b := baseParts s.result D W B g.result.tau
  let p := prototypeTables x q W g.result.mu g.result.tau
  ⟨⟨g.result,b.result.1,b.result.2,p.result⟩,s.steps+g.steps+b.steps+p.steps+8⟩

theorem header_result (x : PermutationInput) (q D W B : ℕ) :
    (header x q D W B).result=
      ⟨(scales (x.n*q) D W B).result,
       (baseParts (x.n*q) D W B (scales (x.n*q) D W B).result.tau).result.1,
       (baseParts (x.n*q) D W B (scales (x.n*q) D W B).result.tau).result.2,
       (prototypeTables x q W (scales (x.n*q) D W B).result.mu
         (scales (x.n*q) D W B).result.tau).result⟩ := by
  simp only [header,unaryMul_result]

def headerBaseInput (n q D W B : ℕ) : ℕ :=
  n*q*W+D+n*q*W+B+n*q+D+W+scaleWidth (n*q) D W B+10

def headerPrototypeInput (n q D W B : ℕ) : ℕ :=
  n*q+n+q+W+2*scaleWidth (n*q) D W B+10

def headerBudget (n q D W B : ℕ) : ℕ :=
  q*(n+3)+scalesBudget (n*q) D W B+
  baseBudget (n*q) D W B (headerBaseInput n q D W B)+
  tablesBudget n q W (headerPrototypeInput n q D W B)+9

theorem pointWidth_mono {a b : ℕ} (h : a≤b) : pointWidth a≤pointWidth b := by
  unfold pointWidth parameterWidth flatWidth
  omega

theorem prototypeWidth_mono {a b : ℕ} (h : a≤b) : prototypeWidth a≤prototypeWidth b := by
  unfold prototypeWidth
  omega

theorem baseBudget_mono (S D W B : ℕ) {a b : ℕ} (h : a≤b) :
    baseBudget S D W B a≤baseBudget S D W B b := by
  unfold baseBudget pointCost parameterCost selectionCost flatCost pointWidth parameterWidth flatWidth
  gcongr

theorem tablesBudget_mono (n q W : ℕ) {a b : ℕ} (h : a≤b) :
    tablesBudget n q W a≤tablesBudget n q W b := by
  unfold tablesBudget prototypeCost partnerCost prototypeWidth
  gcongr

theorem header_valid (x : PermutationInput) (q D W B : ℕ) :
    (header x q D W B).result.scales.mu.Valid ∧
    (header x q D W B).result.scales.tau.Valid ∧
    (∀p∈(header x q D W B).result.originals,p.Valid) ∧
    (∀p∈(header x q D W B).result.frames,p.Valid) ∧
    (header x q D W B).result.prototypes.Valid := by
  have hs := scales_resources (x.n*q) D W B
  have hb := baseParts_valid (x.n*q) D W B _ hs.2.2.1
  have hp := prototypeTables_valid x q W _ _ hs.2.1 hs.2.2.1
  rw [header_result]
  exact ⟨hs.2.1,hs.2.2.1,hb.1,hb.2,hp⟩

theorem header_width (x : PermutationInput) (q D W B : ℕ) :
    (∀p∈(header x q D W B).result.originals,p.width≤pointWidth (headerBaseInput x.n q D W B)) ∧
    (∀p∈(header x q D W B).result.frames,p.width≤pointWidth (headerBaseInput x.n q D W B)) ∧
    (header x q D W B).result.prototypes.Width (prototypeWidth (headerPrototypeInput x.n q D W B)) := by
  let g := (scales (x.n*q) D W B).result
  have hs := scales_resources (x.n*q) D W B
  have hb := baseParts_width (x.n*q) D W B g.tau hs.2.2.1
  have hp := prototypeTables_width x q W g.mu g.tau hs.2.1 hs.2.2.1
  have hmu : g.mu.width≤scaleWidth (x.n*q) D W B := hs.2.2.2.2.1
  have htau : g.tau.width≤scaleWidth (x.n*q) D W B := hs.2.2.2.2.2.1
  have hbw : baseInputWidth (x.n*q) D W B g.tau≤headerBaseInput x.n q D W B := by
    dsimp only [baseInputWidth,headerBaseInput]
    omega
  have hpw : prototypeInput x.n q W g.mu g.tau≤headerPrototypeInput x.n q D W B := by
    dsimp only [prototypeInput,headerPrototypeInput]
    omega
  rw [header_result]
  refine ⟨fun p h => (hb.1 p h).trans (pointWidth_mono hbw),
    fun p h => (hb.2 p h).trans (pointWidth_mono hbw),?_⟩
  exact ⟨fun p h => (hp.1 p h).trans (prototypeWidth_mono hpw),
    fun p h => (hp.2.1 p h).trans (prototypeWidth_mono hpw),
    fun row hr p h => (hp.2.2.1 row hr p h).trans (prototypeWidth_mono hpw),
    fun row hr p h => (hp.2.2.2 row hr p h).trans (prototypeWidth_mono hpw)⟩

theorem header_steps (x : PermutationInput) (q D W B : ℕ) :
    (header x q D W B).steps≤headerBudget x.n q D W B := by
  let g := scales (x.n*q) D W B
  have hs := scales_resources (x.n*q) D W B
  have hb := baseParts_steps (x.n*q) D W B g.result.tau hs.2.2.1
  have hp := prototypeTables_steps x q W g.result.mu g.result.tau hs.2.1 hs.2.2.1
  have hmu : g.result.mu.width≤scaleWidth (x.n*q) D W B := hs.2.2.2.2.1
  have htau : g.result.tau.width≤scaleWidth (x.n*q) D W B := hs.2.2.2.2.2.1
  have hbw : baseInputWidth (x.n*q) D W B g.result.tau≤headerBaseInput x.n q D W B := by
    dsimp only [baseInputWidth,headerBaseInput]
    omega
  have hpw : prototypeInput x.n q W g.result.mu g.result.tau≤headerPrototypeInput x.n q D W B := by
    dsimp only [prototypeInput,headerPrototypeInput]
    omega
  have hb' := hb.trans (baseBudget_mono _ _ _ _ hbw)
  have hp' := hp.trans (tablesBudget_mono _ _ _ hpw)
  have hg : g.steps≤scalesBudget (x.n*q) D W B := hs.2.2.2.2.2.2
  simp only [header,unaryMul_result,unaryMul_steps]
  change q*(x.n+3)+1+g.steps+(baseParts (x.n*q) D W B g.result.tau).steps+
    (prototypeTables x q W g.result.mu g.result.tau).steps+8≤_
  dsimp only [headerBudget]
  omega

theorem header_base (x : PermutationInput) (q D W B : ℕ) (hW : 2≤W) :
    (((header x q D W B).result.originals++(header x q D W B).result.frames).map RawPoint.decode).toFinset=
      Q4.Candidate.ComputedGeometry.fixedBase x.n q D W B ∧
    (((header x q D W B).result.originals++(header x q D W B).result.frames).map RawPoint.decode).Nodup ∧
    (header x q D W B).result.originals.length=x.n*q*W+D+x.n*q*W ∧
    (header x q D W B).result.frames.length=B := by
  have hs := scales_resources (x.n*q) D W B
  have hd := scales_decode x.n q D W B
  rw [header_result]
  simp only
  rw [baseParts_append]
  exact ⟨base_decode x.n q D W B _ hs.2.2.1 (by omega) hd.2.2.2,
    base_nodup x.n q D W B _ hs.2.2.1 hW hd.2.2.2,baseParts_lengths _ _ _ _ _⟩

theorem header_readKey (x : PermutationInput) (q D W B : ℕ) (hq : 0<q) (hW : 2≤W) (hEven : Even B)
    (family : Family) (site gap : Word) (j : Fin (x.n*q)) (e : Fin (W-1))
    (hs : value site=j.val) (he : value gap=e.val) :
    (readKey (header x q D W B).result.prototypes ⟨family,site,gap⟩).result.decode=
      actualTablePoint (Q4.Candidate.ComputedGeometry.prototypeTable
        (Q4.Candidate.ComputedGeometry.geometries x.n q D W B hW hEven x.permutation)) family j e := by
  have hv := scales_resources (x.n*q) D W B
  have hd := scales_decode x.n q D W B
  rw [header_result]
  exact readKey_actual x q D W B hq hW hEven _ _ hv.2.1 hv.2.2.1 hd.2.2.1 hd.2.2.2
    family site gap j e hs he

theorem header_coordinates (x : PermutationInput) (q D W B : ℕ) (hW : 0<W) :
    (header x q D W B).result.originals.map RawPoint.decode=
      (List.finRange (Q4.Candidate.ProgramGeometry.O x.n q D W)).map
        (fun i => Q4.Candidate.ConvexSeparation.original (Q4.Candidate.ComputedGeometry.parameter x.n q D W B i)) ∧
    (header x q D W B).result.frames.map RawPoint.decode=
      (List.finRange B).map (fun i => Q4.Candidate.ConvexSeparation.frame (Q4.Candidate.DoubleCapGrid.frameParameter B i)) := by
  rw [header_result]
  exact baseParts_decode x.n q D W B _ (scales_resources (x.n*q) D W B).2.2.1 hW
    (scales_decode x.n q D W B).2.2.2

theorem header_dimensions (x : PermutationInput) (q D W B : ℕ) :
    (header x q D W B).result.prototypes.Dimensions (x.n*q) (W-1) := by
  rw [header_result]
  exact prototypeTables_dimensions x q W _ _

#print axioms header_result
#print axioms pointWidth_mono
#print axioms prototypeWidth_mono
#print axioms baseBudget_mono
#print axioms tablesBudget_mono
#print axioms header_valid
#print axioms header_width
#print axioms header_steps
#print axioms header_base
#print axioms header_readKey
#print axioms header_coordinates
#print axioms header_dimensions
end Q4.Candidate.ConstructionBitGeometry
