import Q4.Candidate.EffectivePlacement
import Q4.Candidate.ProgramReindexing
import Q4.Candidate.ThresholdEncoding
import Q4.Candidate.ConstructionResourcesInteger
import Q4.Candidate.IntegerCoordinates

/-! Deterministic output coordinates and a signed integer threshold. The
explicit catalogue numbering is related to the old proof numbering by a
permutation; no choice is used by the output algorithm. -/
namespace Q4.Candidate.EffectiveReduction
open Q4.Candidate.ConvexSeparation Q4.Candidate.DoubleCapGrid
open Q4.Candidate.ProgramCount Q4.Candidate.ProgramCatalog
open Q4.Candidate.ProgramGeometry Q4.Candidate.OriginalVertexLayout
open Q4.Candidate.ProgramPlacement Q4.Candidate.CompleteInput
open Q4.Candidate.CompleteDrawing Q4.Candidate.ConvexBackground
open Q4.Candidate.ProposedPalette Q4.Candidate.FreezingParameters
open Q4.Candidate.CatalogTargets
attribute [local irreducible] scale originals frames
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def sourcePairs {n : ℕ} (pi : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1<p.2 ∧ pi p.2<pi p.1)

theorem sourcePairs_eq {n : ℕ} (pi : Equiv.Perm (Fin n)) :
    sourcePairs pi=SourceSelectedEdges.sourcePairs pi := rfl

def programPoints {S gaps B O : ℕ} (d : Recipe S) (g : Geometries S gaps B O)
    (p : Placement d g) : Fin (Fintype.card (Label d gaps)) → Point :=
  fun i => p.points ((EffectivePlacement.labelEquiv d gaps).symm i)

noncomputable def legacyPermutation {S : ℕ} (d : Recipe S) (gaps : ℕ) :
    Equiv.Perm (Fin (Fintype.card (Label d gaps))) :=
  (EffectivePlacement.labelEquiv d gaps).symm.trans (Fintype.equivFin (Label d gaps))

theorem programPoints_eq {S gaps B O : ℕ} (d : Recipe S) (g : Geometries S gaps B O)
    (p : Placement d g) :
    programPoints d g p=ProgramIndex.points d p.points ∘ legacyPermutation d gaps := by
  funext i
  simp [programPoints,ProgramIndex.points,legacyPermutation]

def coordinates (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) :
    Fin (O n q D W+B+Fintype.card (Label d (W-1))) → Point :=
  finCoordinates (ComputedGeometry.parameter n q D W B) (frameParameter B)
    (programPoints d _ (EffectivePlacement.placement n q D W B hW hEven pi d))

def threshold (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) (k : ℤ) : ℤ :=
  ConstructionResourcesInteger.outputThreshold (ComputedGeometry.parameter n q D W B)
    (frameParameter B) (programPoints d _ (EffectivePlacement.placement n q D W B hW hEven pi d))
    (indexedSite (n*q) W D (by omega) (sitePermutation pi)) D q (scale (n*q))
    (sourcePairs pi).card k

theorem coordinates_properties (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) :
    Function.Injective (coordinates n q D W B hW hEven pi d) ∧
    GeneralPosition (Finset.univ.image (coordinates n q D W B hW hEven pi d)) ∧
    ∀v, BinaryPoint (encodingBudget n q D W B d*(602*(O n q D W+B)+2719))
      (coordinates n q D W B hW hEven pi d v) := by
  let p := EffectivePlacement.placement n q D W B hW hEven pi d
  have hc := EffectivePlacement.placement_correct n q D W B hW hEven pi d
  have hi := actual_point_injective n q D W B hW hEven pi d p hc.2.2.2.1 hc.2.2.2.2.1
  have he : Finset.univ.image (fun i => p.points ((EffectivePlacement.labelEquiv d (W-1)).symm i)) =
      Finset.univ.image p.points := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨l,rfl⟩; exact ⟨EffectivePlacement.labelEquiv d (W-1) l,by simp⟩
  have hnewim : Finset.univ.image (coordinates n q D W B hW hEven pi d)=
      p.base ∪ Finset.univ.image p.points := by
    unfold coordinates
    rw [finCoordinates_image,point_image]
    change (Finset.univ.image _ ∪ Finset.univ.image _) ∪
      Finset.univ.image (fun i => p.points ((EffectivePlacement.labelEquiv d (W-1)).symm i)) = _
    rw [he]
    change _ = fixedBase n q D W B ∪ _
    simp only [fixedBase,basePoints,originalParameters,frameParameters,Finset.image_image,Function.comp_def,
      ComputedGeometry.parameter_eq]
  refine ⟨?_,?_,?_⟩
  · unfold coordinates
    rw [programPoints_eq,ProgramReindexing.finCoordinates_comp]
    exact (hi.comp (vertexEquiv _ _ _).symm.injective).comp (ProgramReindexing.vertexPermutation _ _ _).injective
  · rw [hnewim]
    exact hc.2.2.2.2.2
  · intro v
    apply EffectivePlacement.placement_encoded n q D W B hW hEven pi d
    rw [←hnewim]
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

/-- The concrete evaluator has exactly the old floor threshold. The
computable integer algorithm uses four times the common baseline. -/
theorem threshold_eq (n q D W B : ℕ) (hW : 2≤W) (hEven : Even B)
    (pi : Equiv.Perm (Fin n)) (d : Recipe (n*q)) (k : ℤ) :
    let p := EffectivePlacement.placement n q D W B hW hEven pi d
    let rs := ProgramIndex.points d p.points
    let site := indexedSite (n*q) W D (by omega) (sitePermutation pi)
    threshold n q D W B hW hEven pi d k =
      ⌊ActualReductionValue.baseline (parameter n q D W B) (frameParameter B) rs site D+
        (q:ℚ)^2*(scale (n*q):ℚ)^16*((SourceSelectedEdges.sourcePairs pi).card-k)+
        (q:ℚ)^2*(scale (n*q):ℚ)^16/4⌋ := by
  dsimp only
  unfold threshold
  rw [ConstructionResourcesInteger.outputThreshold_eq,programPoints_eq,ProgramReindexing.baseline_comp]
  rfl

theorem threshold_correct (n q D W B : ℕ) (hn : 1≤n)
    (hq : q=2^4*(n+1)) (hWval : W=(scale (n*q))^4)
    (hD : D=512*(n*q)*W) (hBval : B=frames (n*q))
    (hW : 2≤W) (hEven : Even B) (pi : Equiv.Perm (Fin n))
    (d : Recipe (n*q))
    (hd : d=ActualRecipe.recipe (amplitude (n*q) (O n q D W)) (increment (O n q D W))
      (by omega) (sitePermutation pi) (geometries n q D W B hW hEven pi))
    (hframe : ConvexOptimum B (knownZ B)) (hdummy : ConvexOptimum D (knownZ D)) (k : ℤ) :
    let N := O n q D W+B+Fintype.card (Label d (W-1))
    let K := threshold n q D W B hW hEven pi d k
    K.natAbs≤32*N^20*(k.natAbs+1) ∧
    K.natAbs.size≤5+20*N.size+(k.natAbs+1).size ∧
    ((∃chi : Inner N→Bool,
      (Q4.monoCount (plainPairs (coordinates n q D W B hW hEven pi d)).toList chi:ℤ)≤K) ↔
      ∃psi : Fin n→Bool, k≤(Q4.cutCount (SourceSelectedEdges.sourcePairs pi).toList psi:ℤ)) := by
  subst d
  dsimp only
  rw [threshold_eq]
  have hc := ThresholdEncoding.placed_maxcut_threshold_encoding n q D W B hn hq hWval hD hBval
    hW hEven pi (EffectivePlacement.placement n q D W B hW hEven pi _) hframe hdummy k
  dsimp only at hc
  refine ⟨hc.1,hc.2.1,?_⟩
  unfold coordinates
  rw [programPoints_eq,ProgramReindexing.decision_comp]
  exact hc.2.2

def copyFactor (n : ℕ) : ℕ := 2^4*(n+1)
def width (n : ℕ) : ℕ := (scale (n*copyFactor n))^4
def dummyCount (n : ℕ) : ℕ := 512*(n*copyFactor n)*width n
def frameCount (n : ℕ) : ℕ := frames (n*copyFactor n)

theorem width_ge (n : ℕ) (hn : 1≤n) : 2≤width n := by
  exact (dimensions n (copyFactor n) (dummyCount n) (width n) (frameCount n)
    (Nat.mul_pos (by omega) (by unfold copyFactor; positivity)) rfl rfl rfl).1

theorem frameCount_even (n : ℕ) : Even (frameCount n) := by
  obtain ⟨b,hb⟩ := frame_divisible (n*copyFactor n)
  exact ⟨4*b,by change frames (n*copyFactor n)=_; omega⟩

def catalog (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) : Recipe (n*copyFactor n) :=
  ComputedRecipe.recipe (amplitude (n*copyFactor n) (O n (copyFactor n) (dummyCount n) (width n)))
    (increment (O n (copyFactor n) (dummyCount n) (width n)))
    (by have h := width_ge n hn; omega) (sitePermutation pi)
    (ComputedGeometry.geometries n (copyFactor n) (dummyCount n) (width n) (frameCount n)
      (width_ge n hn) (frameCount_even n) pi)

theorem catalog_eq (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) :
    catalog n hn pi=ActualRecipe.recipe
      (amplitude (n*copyFactor n) (O n (copyFactor n) (dummyCount n) (width n)))
      (increment (O n (copyFactor n) (dummyCount n) (width n)))
      (by have h := width_ge n hn; omega) (sitePermutation pi)
      (geometries n (copyFactor n) (dummyCount n) (width n) (frameCount n)
        (width_ge n hn) (frameCount_even n) pi) := by
  unfold catalog
  rw [ComputedRecipe.recipe_eq,ComputedGeometry.geometries_eq]

def size (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) : ℕ :=
  O n (copyFactor n) (dummyCount n) (width n)+frameCount n+
    Fintype.card (Label (catalog n hn pi) (width n-1))

def outputCoordinates (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) : Fin (size n hn pi)→Point :=
  coordinates n (copyFactor n) (dummyCount n) (width n) (frameCount n)
    (width_ge n hn) (frameCount_even n) pi (catalog n hn pi)

def outputPoints (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) : List Point :=
  List.ofFn (outputCoordinates n hn pi)

def outputThreshold (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) (k : ℤ) : ℤ :=
  threshold n (copyFactor n) (dummyCount n) (width n) (frameCount n)
    (width_ge n hn) (frameCount_even n) pi (catalog n hn pi) k

private theorem budget_transfer (n q D W B P : ℕ) (d : Recipe (n*q))
    (hP : Fintype.card (Label d (W-1))=P)
    (hO : O n q D W=originals (n*q)) (hD : D=512*(n*q)*(scale (n*q))^4)
    (hW : W=(scale (n*q))^4) (hB : B=frames (n*q)) :
    encodingBudget n q D W B d*(602*(O n q D W+B)+2719)=
    (10000+8*(n*q+1)+4*(512*(n*q)*(scale (n*q))^4+1)+(scale (n*q))^4+
      frames (n*q)+(originals (n*q)+frames (n*q)+P))*
      (602*(originals (n*q)+frames (n*q))+2719) := by
  unfold encodingBudget
  rw [hP,hO,hD,hW,hB]

/-- Correctness and polynomial output-size certificates for the deterministic
evaluator. This theorem is separate from its operation/resource analysis. -/
theorem deterministic_reduction (n : ℕ) (hn : 1≤n) (pi : Equiv.Perm (Fin n)) (k : ℤ)
    (hconvex : ∀m, ConvexOptimum m (knownZ m)) :
    let N := size n hn pi
    let coords := outputCoordinates n hn pi
    let K := outputThreshold n hn pi k
    N≤3*(2^4270*(n+1)^28)^5 ∧
    Function.Injective coords ∧ GeneralPosition (Finset.univ.image coords) ∧
    (∀v, BinaryPoint (2^17*(2^4270*(n+1)^28)^10) (coords v)) ∧
    K.natAbs≤32*N^20*(k.natAbs+1) ∧
    K.natAbs.size≤5+20*N.size+(k.natAbs+1).size ∧
    ((∃chi : Inner N→Bool, (Q4.monoCount (plainPairs coords).toList chi:ℤ)≤K) ↔
      ∃psi : Fin n→Bool, k≤(Q4.cutCount (SourceSelectedEdges.sourcePairs pi).toList psi:ℤ)) := by
  let q := copyFactor n
  let W := width n
  let D := dummyCount n
  let B := frameCount n
  let d := catalog n hn pi
  let P := Fintype.card (Label d (W-1))
  have hS : 0<n*q := Nat.mul_pos (by omega) (by dsimp [q,copyFactor]; positivity)
  have hd := catalog_eq n hn pi
  have hP : (P:ℝ)≤(2:ℝ)^80*((n*q:ℕ)+1:ℝ)^4*(scale (n*q):ℝ)^3 := by
    have he := congrArg (fun r : Recipe (n*q) => (Fintype.card (Label r (W-1)):ℝ)) hd
    exact he.le.trans (by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
        ActualCatalogParameters.actual_count n q D W B hS rfl rfl rfl (width_ge n hn) (frameCount_even n) pi)
  have hs := CandidateSize.source_polynomial_bounds n q P hn rfl hP
  have hO : O n q D W=originals (n*q) := by
    dsimp only [O,D,W,dummyCount,width,q]
    unfold originals
    ring
  have hK : encodingBudget n q D W B d*(602*(O n q D W+B)+2719)≤
      2^17*(2^4270*(n+1)^28)^10 := by
    exact (budget_transfer n q D W B P d rfl hO rfl rfl rfl).le.trans hs.2
  have hc := coordinates_properties n q D W B (width_ge n hn) (frameCount_even n) pi d
  have ht := threshold_correct n q D W B hn rfl rfl rfl rfl (width_ge n hn)
    (frameCount_even n) pi d hd (hconvex B) (hconvex D) k
  refine ⟨?_,hc.1,hc.2.1,?_,ht.1,ht.2.1,ht.2.2⟩
  · change O n q D W+B+P≤_
    simpa only [hO,B,frameCount,q] using hs.1
  · intro v
    exact ConstructedReduction.binaryPoint_mono hK (hc.2.2 v)

#print axioms programPoints_eq
#print axioms coordinates_properties
#print axioms threshold_eq
#print axioms threshold_correct
#print axioms catalog_eq
#print axioms deterministic_reduction
end Q4.Candidate.EffectiveReduction
