import Q4.Candidate.PermutationBitCount
import Q4.Candidate.ConstructionBitBaselinePolynomial
import Q4.Candidate.ConstructionBitBaselineThreshold

/-! Complete bit computation of the target threshold from the stored drawing
and the explicit source table, including the source edge count and baseline. -/
namespace Q4.Candidate.ConstructionBitThreshold
set_option maxHeartbeats 2000000
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.ConstructionBitBaselineThreshold Q4.Candidate.ConvexSeparation
open Q4.Candidate.ProposedPalette
attribute [local irreducible] baselineRun baselineBudget PermutationBitCount.count PermutationBitCount.countBudget

def run {S : ℕ} (x : PermutationInput) (O B P D q H : ℕ)
    (store : PointStore) (sites : List (Site S)) (k : SignedWord) : Run SignedWord :=
  let b := baselineRun O B P store sites D
  let qw := unaryWord q
  let hw := unaryWord H
  let m := PermutationBitCount.count x
  let out := thresholdRun b.result qw.result hw.result m.result k
  ⟨out.result,b.steps+qw.steps+hw.steps+m.steps+out.steps+5⟩

theorem run_decode {O B P S : ℕ} (x : PermutationInput) (D q H : ℕ)
    (store : PointStore) (sites : List (Site S)) (k : SignedWord)
    (ys : Fin O→ℚ) (ts : Fin B→ℚ) (rs : Fin P→Point) (site : Fin O→Site S)
    (hv : store.Valid (O:=O) (B:=B) (P:=P)) (hr : store.Realizes ys ts rs)
    (hs : SitesRealize sites site) :
    (run x O B P D q H store sites k).result.decode=
      ConstructionResourcesInteger.outputThreshold ys ts rs site D q H
        (SourceSelectedEdges.sourcePairs x.permutation).card k.decode := by
  simp only [run]
  rw [thresholdRun_outputThreshold ys ts rs site D _ _ _ _ _
    (baselineRun_decode store sites ys ts rs site hv hr hs D),
    unaryWord_value,unaryWord_value,PermutationBitCount.count_value]

theorem countBudget_mono {n N : ℕ} (h : n≤N) :
    PermutationBitCount.countBudget n≤PermutationBitCount.countBudget N := by
  unfold PermutationBitCount.countBudget loopBudget
  gcongr

def wordBudget (N L K : ℕ) : ℕ := baselineBudget N L+PermutationBitCount.countBudget N+N+K+2
def totalBudget (N L K : ℕ) : ℕ := baselineBudget N L+60*(N+1)^2+
  32*PermutationBitCount.countBudget N+1000000*(40*wordBudget N L K+40)^2+17

theorem run_resources {O B P S : ℕ} (x : PermutationInput) (D q H N L K : ℕ)
    (store : PointStore) (sites : List (Site S)) (k : SignedWord)
    (hn : x.n≤N) (hO : O≤N) (hB : B≤N) (hP : P≤N) (hD : D≤N) (hS : S≤N)
    (hq : q≤N) (hH : H≤N) (hstore : store.length≤N) (hsites : sites.length≤N)
    (hL : 1≤L) (hv : store.Valid (O:=O) (B:=B) (P:=P))
    (hw : store.Width (O:=O) (B:=B) (P:=P) L) (hk : k.width≤K) :
    (run x O B P D q H store sites k).result.width≤39*wordBudget N L K+23 ∧
    (run x O B P D q H store sites k).steps≤totalBudget N L K := by
  have hb := baselineRun_resources store sites D N L hO hB hP hS hD hstore hsites hL hv hw
  have hm := PermutationBitCount.count_resources x
  have hcm := countBudget_mono hn
  have hqw := unaryWord_length q
  have hhw := unaryWord_length H
  have hqt := unaryWord_steps q
  have hht := unaryWord_steps H
  have ht := thresholdRun_resources (baselineRun O B P store sites D).result (unaryWord q).result
    (unaryWord H).result (PermutationBitCount.count x).result k (wordBudget N L K)
    (by dsimp [wordBudget]; omega) (by have h := hb.1; dsimp [wordBudget]; omega)
    (by dsimp [wordBudget]; omega) (by dsimp [wordBudget]; omega)
    (by have h := hm.1; dsimp [wordBudget]; omega) (by dsimp [wordBudget]; omega)
  refine ⟨ht.1,?_⟩
  have hqt' := hqt.trans (show 30*(q+1)^2≤30*(N+1)^2 by gcongr)
  have hht' := hht.trans (show 30*(H+1)^2≤30*(N+1)^2 by gcongr)
  simp only [run,totalBudget]
  have hb' := hb.2
  have hm' := hm.2
  have ht' := ht.2
  omega

#print axioms run_decode
#print axioms run_resources
end Q4.Candidate.ConstructionBitThreshold
