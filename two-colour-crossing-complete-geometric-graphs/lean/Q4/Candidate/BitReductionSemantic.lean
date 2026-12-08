import Q4.Candidate.BitReductionProgram

namespace Q4.Candidate.BitReduction
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.EncodedReduction Q4.Candidate.ConstructionBitGeometry
open Q4.Candidate.ConstructionBitRecipeFields Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.ConstructionBitBaseline Q4.Candidate.RadiusBitRuntime
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramGeometry
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProposedPalette
open Q4.Candidate.OriginalVertexLayout
attribute [local irreducible] FreezingParameters.scale FreezingParameters.frames
attribute [local irreducible] header place directory ConstructionBitThreshold.run
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem directory_header (x : PermutationInput) (q W D B : ℕ) (hq : 0<q) (hW : 2≤W) :
    (directory x q W D B hq hW).result.1=(header x q D W B).result := by unfold directory; rfl

theorem directory_keys (x : PermutationInput) (q W D B : ℕ)
    (hn : 0<x.n) (hq : 0<q) (hW : 2≤W) (hEven : Even B) (hD : 2*(x.n*q)*W<D) :
    (directory x q W D B hq hW).result.2.map Key.decode=
      (ComputedRecipe.labels (ComputedRecipe.recipe
        (CatalogTargets.amplitude (x.n*q) (O x.n q D W))
        (CatalogTargets.increment (O x.n q D W)) (by omega)
        (sitePermutation x.permutation)
        (ComputedGeometry.geometries x.n q D W B hW hEven x.permutation)) (W-1)).map labelKey := by
  let h := (header x q D W B).result
  let f := (sourceFieldsRun x q W D B hq hW h).result
  unfold directory
  change (orderedRecipeCatalog f.A f.T (W-1) f.rows).result.map Key.decode=_
  exact OrderedRecipeBridge.ordered_recipe_decode f.A f.T f.rows
    (sourceFieldsRun_length x q W D B hq hW h) (W-1) _
    (sourceFieldsRun_recipe x q W D B hn hq hW hEven hD)

theorem place_valid (x : PermutationInput) (q D W B : ℕ) (keys : List Key)
    (O' B' P' : ℕ) :
    (place (header x q D W B).result keys).result.Valid (O:=O') (B:=B') (P:=P') := by
  let K := (keys.map Key.width).sum+1
  have hk : ∀k∈keys,k.width≤K := by
    intro k hm
    exact (List.single_le_sum (fun x _ => Nat.zero_le x) k.width
      (List.mem_map.mpr ⟨k,hm,rfl⟩)).trans (Nat.le_succ _)
  exact (place_header_resources (O':=O') (B':=B') (P':=P') x q D W B keys K (by omega) hk).2.1

theorem core_valid (x : PermutationInput) (q W D B H : ℕ)
    (hq : 0<q) (hW : 2≤W) (k : SignedWord) :
    ∀p∈(core x q W D B H hq hW k).result.points,p.Valid := by
  let keys := (directory x q W D B hq hW).result.2
  let st := (place (header x q D W B).result keys).result
  let K := (keys.map Key.width).sum+1
  have hk : ∀k∈keys,k.width≤K := by
    intro k hm
    exact (List.single_le_sum (fun x _ => Nat.zero_le x) k.width
      (List.mem_map.mpr ⟨k,hm,rfl⟩)).trans (Nat.le_succ _)
  have hr := place_header_resources (O':=st.originals.length) (B':=st.frames.length)
    (P':=st.programs.length) x q D W B keys K (by omega) hk
  have hf := flatten_valid_width st _ rfl rfl rfl hr.2.1 hr.2.2
  simp only [core,directory_header]
  exact fun p hp => (hf p hp).1

theorem core_decode (x : PermutationInput) (q W D B H : ℕ)
    (hq : 0<q) (hW : 2≤W) (hEven : Even B) (d : Recipe (x.n*q)) (k : SignedWord)
    (hkeys : (directory x q W D B hq hW).result.2.map Key.decode=
      (ComputedRecipe.labels d (W-1)).map labelKey) :
    (core x q W D B H hq hW k).result.points.map RawPoint.decode=
      List.ofFn (EffectiveReduction.coordinates x.n q D W B hW hEven x.permutation d) ∧
    (core x q W D B H hq hW k).result.threshold.decode=
      ConstructionResourcesInteger.outputThreshold (ComputedGeometry.parameter x.n q D W B)
        (DoubleCapGrid.frameParameter B)
        (EffectiveReduction.programPoints d _ (EffectivePlacement.placement x.n q D W B hW hEven x.permutation d))
        (indexedSite (x.n*q) W D (by omega) (sitePermutation x.permutation)) D q H
        (SourceSelectedEdges.sourcePairs x.permutation).card k.decode := by
  let keys := (directory x q W D B hq hW).result.2
  have hl := place_lengths x q D W B hq hW hEven d keys hkeys
  constructor
  · simp only [core,directory_header]
    exact flatten_place_decode x q D W B hq hW hEven d keys hkeys
  · simp only [core,directory_header,lengthRun_result]
    rw [unaryMul_result]
    simp only [originalCount_result]
    rw [hl.2.2.1]
    exact ConstructionBitThreshold.run_decode (O:=O x.n q D W) (B:=B)
      (P:=Fintype.card (Label d (W-1))) (S:=x.n*q) x D q H
      (place (header x q D W B).result keys).result
      (sourceSitesRun x q (x.n*q) W D (O x.n q D W)).result k
      (ComputedGeometry.parameter x.n q D W B) (DoubleCapGrid.frameParameter B)
      (EffectiveReduction.programPoints d _ (EffectivePlacement.placement x.n q D W B hW hEven x.permutation d))
      (indexedSite (x.n*q) W D (by omega) (sitePermutation x.permutation))
      (place_valid x q D W B keys _ _ _)
      (place_realizes x q D W B hq hW hEven d keys hkeys)
      (sourceSitesRun_realizes x q W D hq (by omega))

theorem selected_dummy_gt (x : PermutationInput) (hn : 1≤x.n) :
    2*(x.n*EffectiveReduction.copyFactor x.n)*EffectiveReduction.width x.n<EffectiveReduction.dummyCount x.n := by
  have hq : 0<EffectiveReduction.copyFactor x.n := by unfold EffectiveReduction.copyFactor; positivity
  have hw := EffectiveReduction.width_ge x.n hn
  have hp : 0<(x.n*EffectiveReduction.copyFactor x.n)*EffectiveReduction.width x.n := by positivity
  unfold EffectiveReduction.dummyCount
  nlinarith

theorem run_decode (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) :
    (run x hn k).result.points.map RawPoint.decode=EffectiveReduction.outputPoints x.n hn x.permutation ∧
    (run x hn k).result.threshold.decode=EffectiveReduction.outputThreshold x.n hn x.permutation k.decode := by
  rw [run_result]
  exact core_decode x _ _ _ _ _ _ _ (EffectiveReduction.frameCount_even x.n)
    (EffectiveReduction.catalog x.n hn x.permutation) k
    (directory_keys x _ _ _ _ hn _ _ (EffectiveReduction.frameCount_even x.n) (selected_dummy_gt x hn))

theorem run_valid (x : PermutationInput) (hn : 1≤x.n) (k : SignedWord) :
    ∀p∈(run x hn k).result.points,p.Valid := by
  rw [run_result]
  exact core_valid x _ _ _ _ _ _ _ k

#print axioms directory_keys
#print axioms place_valid
#print axioms core_valid
#print axioms core_decode
#print axioms selected_dummy_gt
#print axioms run_decode
#print axioms run_valid
end Q4.Candidate.BitReduction
