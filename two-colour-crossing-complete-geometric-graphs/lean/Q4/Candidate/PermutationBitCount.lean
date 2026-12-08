import Q4.Candidate.ConstructionBitGeometryPermutation
import Q4.Candidate.ConstructionBitBaselineArithmetic
import Q4.Candidate.ConstructionBitRecipeArithmetic

/-! Count source inversions by the actual explicit source word table. This
supplies the edge-count word in the target-threshold computation. -/
namespace Q4.Candidate.PermutationBitCount
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.EncodedReduction
open Q4.Candidate.ConstructionBitGeometry Q4.Candidate.ConstructionBitBaseline
open Q4.Candidate.InsertionBit
open scoped BigOperators

def pairRun (ws : List Word) (i j : ℕ) : Run SignedWord :=
  let a := readList [] ws i
  let b := readList [] ws j
  let order := unaryCompare i j
  let inv := BinaryWordArithmetic.compare b.result a.result
  ⟨if order.result.1 && inv.result.1 then signedOne else signedZero,
    a.steps+b.steps+order.steps+inv.steps+5⟩

theorem source_read (x : PermutationInput) (i : Fin x.n) :
    value (readList [] (sourceWords x).result i.val).result=(x.permutation i).val := by
  rw [readList_result,sourceWords_result]
  have hi : i.val<x.order.length := by rw [x.length]; exact i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,unaryWord_value]
  rfl

theorem pairRun_decode (x : PermutationInput) (i j : Fin x.n) :
    (pairRun (sourceWords x).result i.val j.val).result.decode=
      if i<j ∧ x.permutation j<x.permutation i then 1 else 0 := by
  have hc := (compare_correct (readList [] (sourceWords x).result j.val).result
    (readList [] (sourceWords x).result i.val).result).1
  rw [source_read,source_read] at hc
  have ho := (unaryCompare_correct i.val j.val).1
  simp only [pairRun]
  split_ifs with h h' h'
  · rfl
  · simp only [Bool.and_eq_true] at h
    exact (h' ⟨ho.mp h.1,hc.mp h.2⟩).elim
  · apply (h ?_).elim
    simpa only [Bool.and_eq_true] using And.intro (ho.mpr h'.1) (hc.mpr h'.2)
  · rfl

def countSigned (x : PermutationInput) : Run SignedWord :=
  let ws := sourceWords x
  let r := pairSum x.n x.n (fun ij => pairRun ws.result ij.1.val ij.2.val)
  ⟨r.result,ws.steps+r.steps+1⟩

theorem countSigned_decode (x : PermutationInput) :
    (countSigned x).result.decode=(SourceSelectedEdges.sourcePairs x.permutation).card := by
  simp only [countSigned,pairSum_decode,pairRun_decode]
  rw [SourceSelectedEdges.sourcePairs]
  simp

theorem pairRun_resources (ws : List Word) (i j N L : ℕ)
    (hs : ws.length≤N) (hi : i≤N) (hj : j≤N) (hw : ∀w∈ws,w.length≤L) :
    Bounded (pairRun ws i j) (30*(N+L+2)) := by
  have hlen (a : ℕ) : (readList [] ws a).result.length≤L := by
    rw [readList_result]
    cases h : ws[a]? with
    | none => simp
    | some w => simp; exact hw w (List.mem_of_getElem? h)
  have ha := readList_steps ([] : Word) ws i
  have hb := readList_steps ([] : Word) ws j
  have ho := unaryCompare_steps i j
  have hc := compare_steps (readList [] ws j).result (readList [] ws i).result
  have hci := hlen i
  have hcj := hlen j
  simp only [Bounded,pairRun]
  constructor
  · split_ifs
    · simp only [signedOne,SignedWord.width,List.length_cons,List.length_nil]; omega
    · simp [signedZero,SignedWord.width]
  · omega

def countBudget (n : ℕ) : ℕ :=
  loopBudget n (loopBudget n (30*(2*n+3)))+n*(30*(n+1)^2+2)+2

theorem countSigned_resources (x : PermutationInput) : Bounded (countSigned x) (countBudget x.n) := by
  have hpair := pairSum_bounded x.n x.n x.n (30*(2*x.n+3)) (le_refl _) (le_refl _)
    (fun ij => pairRun (sourceWords x).result ij.1.val ij.2.val) (by
      intro ij
      convert pairRun_resources (sourceWords x).result ij.1.val ij.2.val x.n (x.n+1)
        (le_of_eq (sourceWords_length x)) (by omega) (by omega) (sourceWords_width x) using 1; omega)
  have hs := sourceWords_steps x
  dsimp only [countSigned,Bounded,countBudget]
  exact ⟨by have h := hpair.1; omega,by have h := hpair.2; omega⟩

def count (x : PermutationInput) : Run Word :=
  let z := countSigned x
  let r := ConstructionBitRecipe.naturalPart z.result
  ⟨r.result,z.steps+r.steps+1⟩

theorem count_value (x : PermutationInput) :
    value (count x).result=(SourceSelectedEdges.sourcePairs x.permutation).card := by
  simp [count,ConstructionBitRecipe.naturalPart_value,countSigned_decode]

theorem count_resources (x : PermutationInput) :
    (count x).result.length≤countBudget x.n ∧ (count x).steps≤32*countBudget x.n+12 := by
  have h := countSigned_resources x
  have hl := ConstructionBitRecipe.naturalPart_length (countSigned x).result
  have ht := ConstructionBitRecipe.naturalPart_steps (countSigned x).result
  simp only [count]
  exact ⟨hl.trans h.1,by have hw := h.1; have hs := h.2; omega⟩

#print axioms pairRun_decode
#print axioms countSigned_decode
#print axioms pairRun_resources
#print axioms countSigned_resources
#print axioms count_value
#print axioms count_resources
end Q4.Candidate.PermutationBitCount
