import Q4.Candidate.ConstructionBitGeometryLookup
import Q4.Candidate.ConstructionBitRecipeOrdered
import Q4.Candidate.CatalogueOrder
import Q4.Candidate.ConstructionBitPlacement

/-! The ordered binary copy directory is expanded through the actual finite
prototype tables. Its decoded list is precisely the list used by the already
verified deterministic placement, including every copy and its order. -/
namespace Q4.Candidate.ConstructionBitCopies
open Q4.Candidate.BinaryWordArithmetic Q4.Candidate.InsertionBit
open Q4.Candidate.ConstructionBitGeometry Q4.Candidate.ConstructionBitRecipe
open Q4.Candidate.EncodedReduction Q4.Candidate.ProgramCount
open Q4.Candidate.ProgramField Q4.Candidate.ConvexSeparation

def keyMeaning (t : PrototypeTables) (k : DecodedKey) : Point :=
  match k.1 with
  | .ordinaryLeft => ((t.ordinaryLeft.map RawPoint.decode)[k.2.1]?).getD (0,0)
  | .ordinaryRight => ((t.ordinaryRight.map RawPoint.decode)[k.2.1]?).getD (0,0)
  | .rankLeft => ((((t.rankLeft.map (List.map RawPoint.decode))[k.2.1]?).getD [])[k.2.2]?).getD (0,0)
  | .rankRight => ((((t.rankRight.map (List.map RawPoint.decode))[k.2.1]?).getD [])[k.2.2]?).getD (0,0)

theorem readKey_meaning (t : PrototypeTables) (k : Key) :
    (readKey t k).result.decode=keyMeaning t k.decode := by
  rw [readKey_decode]
  rfl

def run (t : PrototypeTables) (keys : List Key) : Run (List RawPoint) := mapRun (readKey t) keys

theorem run_meaning (t : PrototypeTables) (keys : List Key) :
    (run t keys).result.map RawPoint.decode=(keys.map Key.decode).map (keyMeaning t) := by
  simp only [run,mapRun_result,List.map_map,Function.comp_def,readKey_meaning]

theorem keyMeaning_label (x : PermutationInput) (q D W B : ℕ) (hq : 0<q) (hW : 2≤W) (hEven : Even B)
    (mu tau : RawRat) (hm : mu.Valid) (ht : tau.Valid)
    (hmu : mu.decode=ComputedGeometry.programScale (ComputedGeometry.macros x.n q D) W)
    (htau : tau.decode=ComputedGeometry.cloneScale (ComputedGeometry.macros x.n q D) W B)
    (d : Recipe (x.n*q)) (l : Label d (W-1)) :
    keyMeaning (prototypeTables x q W mu tau).result (labelKey l)=
      ProgramField.prototype d (ComputedGeometry.prototypeTable
        (ComputedGeometry.geometries x.n q D W B hW hEven x.permutation)) l := by
  have hd := prototypeTables_decode x q W hq mu tau hm ht
  rcases l with ⟨j,c⟩ | (⟨j,c⟩ | (⟨j,e,c⟩ | ⟨j,e,c⟩))
  · simp only [labelKey,keyMeaning,hd.1,decodedFamily,List.getElem?_map,finRange_get j,Option.map_some,Option.getD_some]
    rw [hmu]
    rfl
  · simp only [labelKey,keyMeaning,hd.2.1,decodedFamily,List.getElem?_map,finRange_get j,Option.map_some,Option.getD_some]
    rw [hmu]
    rfl
  · simp only [labelKey,keyMeaning,hd.2.2.1,List.getElem?_map,finRange_get j,finRange_get e,Option.map_some,Option.getD_some]
    rw [hmu,htau]
    rfl
  · simp only [labelKey,keyMeaning,hd.2.2.2,List.getElem?_map,finRange_get j,finRange_get e,Option.map_some,Option.getD_some]
    rw [hmu,htau]
    rfl

theorem run_decode (x : PermutationInput) (q D W B : ℕ) (hq : 0<q) (hW : 2≤W) (hEven : Even B)
    (mu tau : RawRat) (hm : mu.Valid) (ht : tau.Valid)
    (hmu : mu.decode=ComputedGeometry.programScale (ComputedGeometry.macros x.n q D) W)
    (htau : tau.decode=ComputedGeometry.cloneScale (ComputedGeometry.macros x.n q D) W B)
    (d : Recipe (x.n*q)) (keys : List Key)
    (hkeys : keys.map Key.decode=(ComputedRecipe.labels d (W-1)).map labelKey) :
    (run (prototypeTables x q W mu tau).result keys).result.map RawPoint.decode=
      EffectivePlacement.prototypeList (ProgramField.prototype d (ComputedGeometry.prototypeTable
        (ComputedGeometry.geometries x.n q D W B hW hEven x.permutation))) (EffectivePlacement.labelEquiv d (W-1)) := by
  rw [run_meaning,hkeys,CatalogueOrder.prototypeList_labels,List.map_map]
  apply List.map_congr_left
  intro l _
  exact keyMeaning_label x q D W B hq hW hEven mu tau hm ht hmu htau d l

theorem run_resources (t : PrototypeTables) (keys : List Key) (S G K L : ℕ)
    (hK : 1≤K) (hL : 1≤L) (hv : t.Valid) (hw : t.Width L) (hd : t.Dimensions S G)
    (hk : ∀k∈keys,k.width≤K) :
    (run t keys).result.length=keys.length ∧
    (∀p∈(run t keys).result,p.Valid) ∧ (∀p∈(run t keys).result,p.width≤L) ∧
    (run t keys).steps≤keys.length*((S+G+2)*(30*K+30)+6)+1 := by
  refine ⟨by simp [run,mapRun_result],?_,?_,?_⟩
  · intro p hp
    rw [run,mapRun_result] at hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact readKey_valid t k hv
  · intro p hp
    rw [run,mapRun_result] at hp
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact readKey_width t k L hL hw
  · apply mapRun_steps
    intro k hmem
    have h := hk k hmem
    apply readKey_steps t k S G K hK _ _ hd
    · dsimp [Key.width] at h; omega
    · dsimp [Key.width] at h; omega

#print axioms keyMeaning_label
#print axioms run_decode
#print axioms run_resources
end Q4.Candidate.ConstructionBitCopies
