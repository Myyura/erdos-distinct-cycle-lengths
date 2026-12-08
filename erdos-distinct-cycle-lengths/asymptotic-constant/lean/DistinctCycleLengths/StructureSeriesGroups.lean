module
public import DistinctCycleLengths.StructureSeriesFlow
public import DistinctCycleLengths.StructureStem

/-! The root-extension edge gets all the actual edges of the inactive
series paths. An active station edge gets its previous private edge group. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount
open scoped Classical
local instance (priority := 3000) seriesGroupsDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
variable {I E : Type*} [Fintype I] {B : I→Type*}
variable (i : I) (gr : E→Finset (B i)) (R : (j:I)→Finset (B j))

def seriesGroup : Option E→Finset (Private B)
  | none => (univ.erase i).sigma R
  | some e => (gr e).map ⟨Sigma.mk i,sigma_mk_injective⟩

theorem series_active (s : Finset (Option E)) (b : B i) :
    (⟨i,b⟩ : Private B)∈s.biUnion (seriesGroup i gr R) ↔ b∈s.eraseNone.biUnion gr := by
  constructor
  · intro hb
    obtain ⟨e,hs,mem⟩ := mem_biUnion.mp hb
    cases e with
    | none => simp [seriesGroup] at mem
    | some e =>
      obtain ⟨a,ha,eq⟩ := mem_map.mp mem
      obtain rfl : a=b := sigma_mk_injective eq
      exact mem_biUnion.mpr ⟨e,mem_eraseNone.mpr hs,ha⟩
  · intro hb
    obtain ⟨e,he,mem⟩ := mem_biUnion.mp hb
    exact mem_biUnion.mpr ⟨some e,mem_eraseNone.mp he,mem_map_of_mem _ mem⟩

theorem series_inactive (s : Finset (Option E)) {j:I} (ne : j≠i) (b : B j) :
    (⟨j,b⟩ : Private B)∈s.biUnion (seriesGroup i gr R) ↔ none∈s ∧ b∈R j := by
  constructor
  · intro hb
    obtain ⟨e,hs,mem⟩ := mem_biUnion.mp hb
    cases e with
    | none => exact ⟨hs,(mem_sigma.mp mem).2⟩
    | some e =>
      obtain ⟨_,_,eq⟩ := mem_map.mp mem
      exact False.elim (ne (congrArg Sigma.fst eq).symm)
  · rintro ⟨hs,hb⟩
    exact mem_biUnion.mpr ⟨none,hs,mem_sigma.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,hb⟩⟩

theorem series_groups_disjoint (sep : ∀e f,e≠f→Disjoint (gr e) (gr f)) (a b : Option E) (ne : a≠b) :
    Disjoint (seriesGroup i gr R a) (seriesGroup i gr R b) := by
  have off (e : E) : Disjoint (seriesGroup i gr R none) (seriesGroup i gr R (some e)) := by
    apply disjoint_left.mpr
    rintro _ h hm
    obtain ⟨b,_,rfl⟩ := mem_map.mp hm
    exact (mem_erase.mp (mem_sigma.mp h).1).1 rfl
  rcases a with _|a <;> rcases b with _|b
  · contradiction
  · exact off b
  · exact (off a).symm
  · apply disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,eq⟩ := mem_map.mp hb
    obtain rfl : y=x := sigma_mk_injective eq
    exact disjoint_left.mp (sep a b (fun same => ne (congrArg some same))) hx hy

def addParity (z : Finset E) (p : ZMod 2) : Finset (Option E) :=
  if p=1 then z.insertNone else z.map Function.Embedding.some
@[simp] theorem in_addParity (z : Finset E) (p : ZMod 2) {e : E} : some e∈addParity z p ↔ e∈z := by
  by_cases eq : p=1 <;> simp [addParity,eq]
@[simp] theorem none_addParity (z : Finset E) (p : ZMod 2) : none∈addParity z p ↔ p=1 := by
  by_cases eq : p=1 <;> simp [addParity,eq]
@[simp] theorem erase_addParity (z : Finset E) (p : ZMod 2) : (addParity z p).eraseNone=z := by ext; simp

end DistinctCycleLengths.Structure
