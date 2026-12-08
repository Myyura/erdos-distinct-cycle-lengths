import Q4.Candidate.ConstructionBitRecipeFieldsSource
import Q4.Candidate.ConstructionBitThreshold
import Q4.Candidate.ConstructionUnaryParameters
import Q4.Candidate.OrderedRecipeBridge
import Q4.Candidate.IntegerCoordinateBitBridge

/-! The complete reduction executes the word algorithms in data-dependency
order. Dimension casts carry proofs only; every runtime count is produced by
the unary arithmetic or list traversal appearing in this program. -/
namespace Q4.Candidate.BitReduction
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.ConstructionBitRecipeFields Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionUnaryParameters
open Q4.Candidate.RadiusBitRuntime
set_option maxRecDepth 4096

structure Output where
  points : List RawPoint
  threshold : SignedWord

def directory (x : PermutationInput) (q W D B : ℕ) (hq : 0<q) (hW : 2≤W) :
    Run (Header × List Key) :=
  let h := header x q D W B
  let f := sourceFieldsRun x q W D B hq hW h.result
  let keys := orderedRecipeCatalog f.result.A f.result.T (W-1) f.result.rows
  ⟨(h.result,keys.result),h.steps+f.steps+keys.steps+3⟩

def core (x : PermutationInput) (q W D B H : ℕ) (hq : 0<q) (hW : 2≤W)
    (k : SignedWord) : Run Output :=
  let dir := directory x q W D B hq hW
  let st := place dir.result.1 dir.result.2
  let s := unaryMul x.n q
  let o := originalCount s.result D W
  let p := lengthRun st.result.programs
  let sites := sourceSitesRun x q s.result W D o.result
  let threshold := ConstructionBitThreshold.run x o.result B p.result D q H st.result sites.result k
  let out := flatten st.result
  ⟨⟨out.result,threshold.result⟩,
    dir.steps+st.steps+s.steps+o.steps+p.steps+sites.steps+threshold.steps+out.steps+8⟩

theorem parameter_copies_pos (n : ℕ) : 0<(parameters n).result.copies := by
  rw [parameters_result,specification_copies]
  unfold EffectiveReduction.copyFactor
  positivity

theorem parameter_width_ge (n : ℕ) (hn : 1≤n) : 2≤(parameters n).result.width := by
  rw [parameters_result,specification_width]
  exact EffectiveReduction.width_ge n hn

def run (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) : Run Output :=
  let p := parameters x.n
  let out := core x p.result.copies p.result.width p.result.dummy p.result.frames p.result.scale
    (parameter_copies_pos x.n) (parameter_width_ge x.n hn) k
  ⟨out.result,p.steps+out.steps+1⟩

theorem run_result (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) :
    (run x hn k).result=
      (core x (EffectiveReduction.copyFactor x.n) (EffectiveReduction.width x.n)
        (EffectiveReduction.dummyCount x.n) (EffectiveReduction.frameCount x.n)
        (FreezingParameters.scale (x.n*EffectiveReduction.copyFactor x.n))
        (by unfold EffectiveReduction.copyFactor; positivity) (EffectiveReduction.width_ge x.n hn) k).result := by
  simp only [run,parameters_result,specification_copies,specification_width,specification_dummy,
    specification_frames]
  rfl

#print axioms parameter_copies_pos
#print axioms parameter_width_ge
#print axioms run_result
end Q4.Candidate.BitReduction
