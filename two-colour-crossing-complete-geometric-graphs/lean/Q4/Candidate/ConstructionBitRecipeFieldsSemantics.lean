import Q4.Candidate.ConstructionBitRecipeFieldsRows

namespace Q4.Candidate.ConstructionBitRecipeFields
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexSeparation
open Q4.Candidate.ProposedPalette Q4.Candidate.DoubleCapGrid Q4.Candidate.ProgramCatalog
open scoped BigOperators

def RowInput.Realizes {S W D B : ℕ} (hW : 2≤W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) (r : RowInput (S*W+D+S*W)) : Prop :=
  r.reference=RecipeFieldBridge.referenceEdge S W D pi j ⟨0,by omega⟩ ⟨0,by omega⟩ ∧
  r.nextLeft=RecipeFieldBridge.referenceEdge S W D pi j ⟨1,hW⟩ ⟨0,by omega⟩ ∧
  r.nextRight=RecipeFieldBridge.referenceEdge S W D pi j ⟨0,by omega⟩ ⟨1,hW⟩ ∧
  r.ordinaryLeft.decode=ordinary (g.ordinaryLeft j).2.a (g.ordinaryLeft j).2.mu ∧
  r.ordinaryRight.decode=ordinary (g.ordinaryRight j).2.a (g.ordinaryRight j).2.mu ∧
  r.rankLeft.map RawPoint.decode=(List.finRange (W-1)).map (fun h => ComputedRecipe.leftPoint (g.rankLeft j h).2) ∧
  r.rankRight.map RawPoint.decode=(List.finRange (W-1)).map (fun h => ComputedRecipe.rightPoint (g.rankRight j h).2)

def RowMatches {S W D B : ℕ} (hW : 0<W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) (f : FieldRow) : Prop :=
  f.beta.decode=ActualRecipe.beta hW pi g.ys j ∧
  f.alphaLeft.decode=ActualRecipe.ordinaryLeftWeight hW pi g j ∧
  f.alphaRight.decode=ActualRecipe.ordinaryRightWeight hW pi g j ∧
  value f.slopeLeft=ActualRecipe.leftSlope S W D hW pi j ∧
  value f.slopeRight=ActualRecipe.rightSlope S W D hW pi j ∧
  weightValue f.weightsLeft=ActualRecipe.rankLeftWeight g j ∧
  weightValue f.weightsRight=ActualRecipe.rankRightWeight g j

theorem weightValue_of_map (ws : List Word) (n : ℕ) (f : ℕ→ℕ)
    (hm : ws.map value=(List.finRange n).map (fun i => f i.val))
    (hout : ∀ i, n ≤ i → f i=0) : weightValue ws=f := by
  funext i
  have he : weightValue ws i=((ws.map value)[i]?).getD 0 := by
    cases h : ws[i]? <;> simp [weightValue,readWord_value,List.getElem?_map,h,value]
  rw [he,hm]
  by_cases hi : i<n
  · simp [hi]
  · simp [hi,hout i (by omega)]

theorem rowFieldsRun_matches {S W D B : ℕ} (s : PointStore) (sites : List (Site S))
    (hS : 0<S) (hW : 2≤W) (pi : Equiv.Perm (Fin S))
    (g : Geometries S (W-1) B (S*W+D+S*W)) (j : Fin S) (r : RowInput (S*W+D+S*W))
    (hy : StrictMono g.ys) (hD : 2*S*W<D)
    (hv : s.Valid (O:=S*W+D+S*W) (B:=B) (P:=0))
    (hr : s.Realizes g.ys (frameParameter B) emptyPoints)
    (ht : SitesRealize sites (indexedSite S W D (by omega) pi))
    (rv : r.Valid) (rr : r.Realizes hW pi g j) :
    RowMatches (by omega) pi g j (rowFieldsRun s sites B r).result := by
  let site := indexedSite S W D (show 0<W by omega) pi
  have hv0 := originals_valid s hv
  have hr0 := originals_realize s g.ys hr
  have hb := paletteFieldRun_decode s sites g.ys site r.reference hv0 hr0 ht
  have hl := paletteFieldRun_decode s sites g.ys site r.nextLeft hv0 hr0 ht
  have hh := paletteFieldRun_decode s sites g.ys site r.nextRight hv0 hr0 ht
  have slopes := RecipeFieldBridge.slopes_from_fields S W D hS hW pi g.ys hy hD j
  dsimp only [RowMatches,rowFieldsRun]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hb,rr.1]
    rfl
  · rw [ordinaryWeightRun_decode s g.ys r.ordinaryLeft _ _ false rv.1 hv hr,
      rr.1,rr.2.2.2.1,←ComputedRecipe.ordinaryLeftWeight_eq]
    simp only [Bool.false_eq_true,ite_false,ComputedRecipe.ordinaryLeftWeight,
      ComputedRecipe.ordinaryCoefficient,coefficient,RecipeFieldBridge.referenceEdge,g.ys_ol,Q4.JointProbe.spin]
    rfl
  · rw [ordinaryWeightRun_decode s g.ys r.ordinaryRight _ _ true rv.2.1 hv hr,
      rr.1,rr.2.2.2.2.1,←ComputedRecipe.ordinaryRightWeight_eq]
    simp only [ite_true,ComputedRecipe.ordinaryRightWeight,ComputedRecipe.ordinaryCoefficient,
      coefficient,RecipeFieldBridge.referenceEdge,g.ys_or,Q4.JointProbe.spin]
    rfl
  · rw [slopeRun_value,hb,hl,rr.1,rr.2.1]
    exact slopes.1
  · rw [slopeRun_value,hb,hh,rr.1,rr.2.2.1]
    exact slopes.2
  · rw [←ComputedRecipe.rankLeftWeight_eq]
    apply weightValue_of_map _ (W-1) (ComputedRecipe.rankLeftWeight g j)
    · rw [mapList_result,List.map_map]
      simp only [Function.comp_def]
      have he : r.rankLeft.map (fun p => value (rankWeightRun s B (S*W+D+S*W) p false).result)=
          (r.rankLeft.map RawPoint.decode).map (fun p => (ComputedRecipe.totalWeight (B:=B) g.ys p).toNat) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        simpa using rankWeightRun_value s g.ys p false (rv.2.2.1 p hp) hv hr
      rw [he,rr.2.2.2.2.2.1,List.map_map]
      apply List.map_congr_left
      intro h _
      simp [ComputedRecipe.rankLeftWeight,h.isLt,g.ys_rl]
    · intro i hi
      simp [ComputedRecipe.rankLeftWeight,show ¬i<W-1 by omega]
  · rw [←ComputedRecipe.rankRightWeight_eq]
    apply weightValue_of_map _ (W-1) (ComputedRecipe.rankRightWeight g j)
    · rw [mapList_result,List.map_map]
      simp only [Function.comp_def]
      have he : r.rankRight.map (fun p => value (rankWeightRun s B (S*W+D+S*W) p true).result)=
          (r.rankRight.map RawPoint.decode).map (fun p => (-ComputedRecipe.totalWeight (B:=B) g.ys p).toNat) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro p hp
        simpa using rankWeightRun_value s g.ys p true (rv.2.2.2 p hp) hv hr
      rw [he,rr.2.2.2.2.2.2,List.map_map]
      apply List.map_congr_left
      intro h _
      simp [ComputedRecipe.rankRightWeight,h.isLt,g.ys_rr]
    · intro i hi
      simp [ComputedRecipe.rankRightWeight,show ¬i<W-1 by omega]

end Q4.Candidate.ConstructionBitRecipeFields

#print axioms Q4.Candidate.ConstructionBitRecipeFields.rowFieldsRun_matches
