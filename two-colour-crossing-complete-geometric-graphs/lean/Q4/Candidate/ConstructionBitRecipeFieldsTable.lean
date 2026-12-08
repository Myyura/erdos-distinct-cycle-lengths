import Q4.Candidate.ConstructionBitRecipeFieldsSemantics
import Q4.Candidate.ConstructionBitRecipeFieldsTargets

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexSeparation
open Q4.Candidate.ProposedPalette Q4.Candidate.DoubleCapGrid Q4.Candidate.ProgramCatalog

def fieldsRun {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ)
    (rows : List (RowInput O)) : Run (List FieldRow) := mapList (rowFieldsRun s sites B) rows

theorem fieldsRun_result {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ) (rows : List (RowInput O)) :
    (fieldsRun s sites B rows).result=rows.map (fun r => (rowFieldsRun s sites B r).result) := mapList_result _ _
theorem fieldsRun_length {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ) (rows : List (RowInput O)) :
    (fieldsRun s sites B rows).result.length=rows.length := by simp [fieldsRun_result]

def fieldAt {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ)
    (rows : List (RowInput O)) (hlen : rows.length=S) (j : Fin S) : FieldRow :=
  (fieldsRun s sites B rows).result.get ⟨j.val,by rw [fieldsRun_length,hlen]; exact j.isLt⟩

theorem fieldAt_eq {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ)
    (rows : List (RowInput O)) (hlen : rows.length=S) (j : Fin S) :
    fieldAt s sites B rows hlen j=
      (rowFieldsRun s sites B (rows.get ⟨j.val,by rw [hlen]; exact j.isLt⟩)).result := by
  simp [fieldAt,fieldsRun_result,List.get_eq_getElem]

theorem matches_recipe {S W D B : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (A T : SignedWord) (fs : Fin S→FieldRow)
    (h : ∀j,RowMatches hW pi g j (fs j)) :
    fieldRecipe A T fs (W-1)=ComputedRecipe.recipe A.decode T.decode hW pi g := by
  have hb : (fun j => (fs j).beta.decode)=ActualRecipe.beta hW pi g.ys := funext (fun j => (h j).1)
  have ha : (fun j => (fs j).alphaLeft.decode)=ComputedRecipe.ordinaryLeftWeight hW pi g := by
    funext j; exact (h j).2.1.trans (ComputedRecipe.ordinaryLeftWeight_eq hW pi g j).symm
  have har : (fun j => (fs j).alphaRight.decode)=ComputedRecipe.ordinaryRightWeight hW pi g := by
    funext j; exact (h j).2.2.1.trans (ComputedRecipe.ordinaryRightWeight_eq hW pi g j).symm
  have hl : (fun j => value (fs j).slopeLeft)=ActualRecipe.leftSlope S W D hW pi := funext (fun j => (h j).2.2.2.1)
  have hr : (fun j => value (fs j).slopeRight)=ActualRecipe.rightSlope S W D hW pi := funext (fun j => (h j).2.2.2.2.1)
  have hwl : (fun j => weightValue (fs j).weightsLeft)=ComputedRecipe.rankLeftWeight g := by
    funext j; exact (h j).2.2.2.2.2.1.trans (ComputedRecipe.rankLeftWeight_eq g j).symm
  have hwr : (fun j => weightValue (fs j).weightsRight)=ComputedRecipe.rankRightWeight g := by
    funext j; exact (h j).2.2.2.2.2.2.trans (ComputedRecipe.rankRightWeight_eq g j).symm
  simp only [fieldRecipe,ComputedRecipe.recipe,ComputedRecipe.cumulative,hl,hr,hwl,hwr]
  congr 1
  · funext j
    rw [show (fs j).beta.decode=ActualRecipe.beta hW pi g.ys j from congrFun hb j,
    show value (fs j).slopeRight=ActualRecipe.rightSlope S W D hW pi j from congrFun hr j,
    show weightValue (fs j).weightsRight=ComputedRecipe.rankRightWeight g j from congrFun hwr j]
  · funext j
    rw [show (fs j).alphaLeft.decode=ComputedRecipe.ordinaryLeftWeight hW pi g j from congrFun ha j]
  · funext j
    rw [show (fs j).alphaRight.decode=ComputedRecipe.ordinaryRightWeight hW pi g j from congrFun har j]

theorem fieldsRun_recipe {S W D B : ℕ} (s : PointStore) (sites : List (Site S))
    (hS : 0<S) (hW : 2≤W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (rows : List (RowInput (S*W+D+S*W)))
    (hlen : rows.length=S) (hy : StrictMono g.ys) (hD : 2*S*W<D)
    (hv : s.Valid (O:=S*W+D+S*W) (B:=B) (P:=0))
    (hr : s.Realizes g.ys (frameParameter B) emptyPoints)
    (ht : SitesRealize sites (indexedSite S W D (by omega) pi))
    (rv : ∀r∈rows,r.Valid)
    (rr : ∀j : Fin S,(rows.get ⟨j.val,by rw [hlen]; exact j.isLt⟩).Realizes hW pi g j) :
    fieldRecipe (targetsRun S (S*W+D+S*W)).result.1 (targetsRun S (S*W+D+S*W)).result.2
      (fieldAt s sites B rows hlen) (W-1)=
    ComputedRecipe.recipe (CatalogTargets.amplitude S (S*W+D+S*W))
      (CatalogTargets.increment (S*W+D+S*W)) (by omega) pi g := by
  rw [matches_recipe (by omega) pi g _ _ _ ?_,(targetsRun_decode S _).1,(targetsRun_decode S _).2]
  intro j
  rw [fieldAt_eq]
  exact rowFieldsRun_matches s sites hS hW pi g j _ hy hD hv hr ht
    (rv _ (List.get_mem _ _)) (rr j)

structure FieldsOutput where
  A : SignedWord
  T : SignedWord
  rows : List FieldRow

def completeFieldsRun {O S : ℕ} (s : PointStore) (sites : List (Site S)) (B : ℕ)
    (rows : List (RowInput O)) : Run FieldsOutput :=
  let t := targetsRun S O
  let f := fieldsRun s sites B rows
  ⟨⟨t.result.1,t.result.2,f.result⟩,t.steps+f.steps+2⟩

def fieldsBudget (N L : ℕ) : ℕ := targetsBudget N+N*(rowFieldsBudget N L+1)+3

theorem completeFieldsRun_resources {O B S : ℕ} (s : PointStore) (sites : List (Site S))
    (rows : List (RowInput O)) (N L : ℕ) (hO : O≤N) (hB : B≤N) (hS : S≤N)
    (hs : s.length≤N) (ht : sites.length≤N) (hlen : rows.length≤N) (hL : 1≤L)
    (hv : s.Valid (O:=O) (B:=B) (P:=0)) (hw : s.Width (O:=O) (B:=B) (P:=0) L)
    (rv : ∀r∈rows,r.Valid) (rw : ∀r∈rows,r.Width L)
    (hlr : ∀r∈rows,r.rankLeft.length≤N ∧ r.rankRight.length≤N) :
    (completeFieldsRun s sites B rows).result.A.width≤targetsBudget N ∧
    (completeFieldsRun s sites B rows).result.T.width≤targetsBudget N ∧
    (∀f∈(completeFieldsRun s sites B rows).result.rows,FieldsBound (rowFieldsBudget N L) f) ∧
    (completeFieldsRun s sites B rows).result.rows.length=rows.length ∧
    (completeFieldsRun s sites B rows).steps≤fieldsBudget N L := by
  have htr := targetsRun_resources S O N hS hO
  have hrow (r : RowInput O) (hr : r∈rows) := rowFieldsRun_resources s sites r N L hO hB hS hs ht
    (hlr r hr).1 (hlr r hr).2 hL hv hw (rv r hr) (rw r hr)
  have hmap := mapList_steps (rowFieldsRun s sites B) rows (rowFieldsBudget N L) (fun r hr => (hrow r hr).2)
  refine ⟨htr.1,htr.2.1,?_,fieldsRun_length s sites B rows,?_⟩
  · intro f hf
    change f∈(fieldsRun s sites B rows).result at hf
    rw [fieldsRun_result] at hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
    exact (hrow r hr).1
  · have hmap' := hmap.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
    dsimp only [completeFieldsRun,fieldsRun,fieldsBudget]
    nlinarith [htr.2.2]

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.fieldsRun_recipe
#print axioms Q4.Candidate.ConstructionBitRecipeFields.completeFieldsRun_resources
