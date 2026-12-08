import Q4.Candidate.ConstructionBitRecipeFieldsIndices
import Q4.Candidate.ConstructionBitRecipeCatalog

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.ConstructionBitRecipe Q4.Candidate.EncodedReduction
open Q4.Candidate.OriginalVertexLayout Q4.Candidate.CompleteDrawing
open Q4.Candidate.ProposedPalette

def unitLength : List Unit→Run ℕ
  | [] => ⟨0,1⟩
  | _::xs => let r := unitLength xs; ⟨r.result+1,r.steps+1⟩
theorem unitLength_result (xs : List Unit) : (unitLength xs).result=xs.length := by
  induction xs <;> simp_all [unitLength]
theorem unitLength_steps (xs : List Unit) : (unitLength xs).steps=xs.length+1 := by
  induction xs <;> simp_all [unitLength]

/-- Expanding a bounded index is a real unary traversal, not a call to the
mathematical binary decoder inside the executable program. -/
def wordIndex (w : Word) : Run ℕ :=
  let u := unary w
  let n := unitLength u.result
  ⟨n.result,u.steps+n.steps+1⟩
theorem wordIndex_result (w : Word) : (wordIndex w).result=value w := by
  simp only [wordIndex,unitLength_result,unary_length]
theorem wordIndex_steps (w : Word) : (wordIndex w).steps≤5*value w+3*w.length+3 := by
  have h := unary_steps w
  simp only [wordIndex,unitLength_steps,unary_length]
  omega

@[ext] structure References (O : ℕ) where
  base : Inner O
  left : Inner O
  right : Inner O

def referencesRun (O : ℕ) (a b : Word) (ha : value a+1<O) (hb : value b+1<O)
    (hab : value a+1<value b) : Run (References O) :=
  let i := wordIndex a
  let j := wordIndex b
  let i0 : Fin O := ⟨i.result,by dsimp [i]; rw [wordIndex_result]; omega⟩
  let i1 : Fin O := ⟨i.result+1,by dsimp [i]; rw [wordIndex_result]; exact ha⟩
  let j0 : Fin O := ⟨j.result,by dsimp [j]; rw [wordIndex_result]; omega⟩
  let j1 : Fin O := ⟨j.result+1,by dsimp [j]; rw [wordIndex_result]; exact hb⟩
  ⟨⟨⟨(i0,j0),by change i.result<j.result; dsimp [i,j]; rw [wordIndex_result,wordIndex_result]; omega⟩,
     ⟨(i1,j0),by change i.result+1<j.result; dsimp [i,j]; rw [wordIndex_result,wordIndex_result]; exact hab⟩,
     ⟨(i0,j1),by change i.result<j.result+1; dsimp [i,j]; rw [wordIndex_result,wordIndex_result]; omega⟩⟩,
    i.steps+j.steps+9⟩

theorem referencesRun_steps (O : ℕ) (a b : Word) (ha : value a+1<O) (hb : value b+1<O)
    (hab : value a+1<value b) :
    (referencesRun O a b ha hb hab).steps≤10*O+3*(a.length+b.length)+15 := by
  have hi := wordIndex_steps a
  have hj := wordIndex_steps b
  dsimp only [referencesRun]
  omega

theorem source_reference_bounds (x : PermutationInput) (q W D : ℕ) (hW : 2≤W) (j : Fin (x.n*q)) :
    j.val*W+1<(x.n*q)*W+D+(x.n*q)*W ∧
    (x.n*q)*W+D+(latePhysical x.permutation j).val*W+1<(x.n*q)*W+D+(x.n*q)*W ∧
    j.val*W+1<(x.n*q)*W+D+(latePhysical x.permutation j).val*W := by
  have hj := Nat.mul_le_mul_right W (show j.val+1≤x.n*q by omega)
  have hl := Nat.mul_le_mul_right W (show (latePhysical x.permutation j).val+1≤x.n*q by omega)
  constructor
  · nlinarith
  constructor <;> nlinarith

def sourceReferencesRun (x : PermutationInput) (ws : List Word) (hws : ws=(sourceWords x).result)
    (q W D : ℕ) (hq : 0<q) (hW : 2≤W) (j : Fin (x.n*q)) :
    Run (References ((x.n*q)*W+D+(x.n*q)*W)) :=
  let count := unaryMul x.n q
  let starts := blockStartsRun ws x.n q count.result W D j.val
  have he := blockStartsRun_source x q W D hq j
  have bounds := source_reference_bounds x q W D hW j
  have ha : value starts.result.1+1<(x.n*q)*W+D+(x.n*q)*W := by
    dsimp only [starts,count]; rw [unaryMul_result,hws,he.1]; exact bounds.1
  have hb : value starts.result.2+1<(x.n*q)*W+D+(x.n*q)*W := by
    dsimp only [starts,count]; rw [unaryMul_result,hws,he.2]; exact bounds.2.1
  have hab : value starts.result.1+1<value starts.result.2 := by
    dsimp only [starts,count]; rw [unaryMul_result,hws,he.1,he.2]; exact bounds.2.2
  let r := referencesRun _ starts.result.1 starts.result.2 ha hb hab
  ⟨r.result,count.steps+starts.steps+r.steps+3⟩

def expectedReferences (S W D : ℕ) (pi : Equiv.Perm (Fin S)) (hW : 2≤W) (j : Fin S) :
    References (S*W+D+S*W) :=
  ⟨RecipeFieldBridge.referenceEdge S W D pi j ⟨0,by omega⟩ ⟨0,by omega⟩,
   RecipeFieldBridge.referenceEdge S W D pi j ⟨1,hW⟩ ⟨0,by omega⟩,
   RecipeFieldBridge.referenceEdge S W D pi j ⟨0,by omega⟩ ⟨1,hW⟩⟩

theorem sourceReferencesRun_result (x : PermutationInput) (ws : List Word) (hws : ws=(sourceWords x).result)
    (q W D : ℕ) (hq : 0<q) (hW : 2≤W) (j : Fin (x.n*q)) :
    (sourceReferencesRun x ws hws q W D hq hW j).result=
      expectedReferences (x.n*q) W D (sitePermutation x.permutation) hW j := by
  have he := (blockStartsRun_source x q W D hq j).1
  have hl := (blockStartsRun_source x q W D hq j).2
  subst ws
  ext <;> simp only [sourceReferencesRun,unaryMul_result,referencesRun,wordIndex_result,he,hl,
    expectedReferences,RecipeFieldBridge.referenceEdge,earlyEndpoint,lateEndpoint,
    PaletteCounting.endpoint,sitePermutation,Equiv.symm_symm,Fin.val_mk,Nat.add_zero]

def referenceBudget (N : ℕ) : ℕ := blockStartsBudget N+40*(N+1)+N*(N+3)+22
theorem sourceReferencesRun_steps (x : PermutationInput) (ws : List Word) (hws : ws=(sourceWords x).result)
    (q W D : ℕ) (hq : 0<q) (hW : 2≤W) (j : Fin (x.n*q)) (N : ℕ)
    (hn : x.n≤N) (hqn : q≤N) (hsn : x.n*q≤N) (hwn : W≤N) (hdn : D≤N)
    (hon : (x.n*q)*W+D+(x.n*q)*W≤N) :
    (sourceReferencesRun x ws hws q W D hq hW j).steps≤referenceBudget N := by
  have hb := blockStartsRun_resources ws x.n q (x.n*q) W D j.val N hn hqn hsn hwn hdn
    (j.isLt.le.trans hsn) (by rw [hws,sourceWords_length]; exact hn)
    (fun w hw => by rw [hws] at hw; exact (sourceWords_width x w hw).trans (by omega))
  have he := blockStartsRun_source x q W D hq j
  have bounds := source_reference_bounds x q W D hW j
  have ha : value (blockStartsRun ws x.n q (x.n*q) W D j.val).result.1+1<(x.n*q)*W+D+(x.n*q)*W := by
    rw [hws,he.1]; exact bounds.1
  have hz : value (blockStartsRun ws x.n q (x.n*q) W D j.val).result.2+1<(x.n*q)*W+D+(x.n*q)*W := by
    rw [hws,he.2]; exact bounds.2.1
  have hab : value (blockStartsRun ws x.n q (x.n*q) W D j.val).result.1+1<
      value (blockStartsRun ws x.n q (x.n*q) W D j.val).result.2 := by
    rw [hws,he.1,he.2]; exact bounds.2.2
  have hi := referencesRun_steps ((x.n*q)*W+D+(x.n*q)*W)
    (blockStartsRun ws x.n q (x.n*q) W D j.val).result.1
    (blockStartsRun ws x.n q (x.n*q) W D j.val).result.2 ha hz hab
  have hu : (unaryMul x.n q).steps≤N*(N+3)+1 := by rw [unaryMul_steps]; gcongr
  simp only [sourceReferencesRun,unaryMul_result,referenceBudget]
  nlinarith [hb.1,hb.2.1,hb.2.2]

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.wordIndex_result
#print axioms Q4.Candidate.ConstructionBitRecipeFields.sourceReferencesRun_result
#print axioms Q4.Candidate.ConstructionBitRecipeFields.sourceReferencesRun_steps
