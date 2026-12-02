module
public import DistinctCycleLengths.StructureSeriesGroups

/-! Unary series reconstruction at a real series frame. Paths through every
inactive child become the single new spine edge. -/
@[expose] public section
noncomputable section
namespace DistinctCycleLengths.Structure
open Finset RigidApex TwoTrees Mesh.EarCount Stations NetworkBudget
open scoped Classical
local instance (priority := 3000) unaryTransferDecEq {ι : Type*} {K : ι→Type*} : DecidableEq (Private K) := Classical.decEq _
variable {E V I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
variable {g : E→V×V} {u v : V} {base : I→X×X} {x y : X}
variable {B W : I→Type*} [∀i,Fintype (B i)] [∀i,Fintype (W i)] [∀i,DecidableEq (W i)]
variable (N : (i:I)→B i→External (W i)×External (W i))

def unaryTransfer (i : I) (other : ∃j,j≠i) (xy : x≠y) (chain : PathSet base x y univ)
    (L : OpenTransfer g u v (N i) (.inl false) (.inl true))
    (R : (j:I)→Finset (B j)) (route : ∀j,j≠i→PathSet (N j) (.inl false) (.inl true) (R j)) :
    OpenTransfer (stem g u) none (some v) (expand base N) (.inl x) (.inl y) := by
  let gr := seriesGroup i L.group R
  have active (s : Finset (Option E)) : privateFiber (s.biUnion gr) i=s.eraseNone.biUnion L.group := by
    ext e; exact mem_privateFiber.trans (series_active i L.group R s e)
  have inactive (s : Finset (Option E)) {j} (ne : j≠i) : privateFiber (s.biUnion gr) j = if none∈s then R j else ∅ := by
    ext e
    rw [mem_privateFiber,series_inactive i L.group R s ne e]
    by_cases take : none∈s <;> simp [take]
  let o := other.choose
  have oi : o≠i := other.choose_spec
  refine ⟨gr,?_,series_groups_disjoint _ _ _ L.disjoint,?_,?_⟩
  · rintro (_|e)
    · obtain ⟨b,hb⟩ := (route o oi).1.1
      exact ⟨⟨o,b⟩,mem_sigma.mpr ⟨mem_erase.mpr ⟨oi,mem_univ _⟩,hb⟩⟩
    · exact (L.nonempty e).map
  · intro s p f
    obtain ⟨pp,branch⟩ := (stem_flow g u v s p).mp f
    apply (series_flow N xy chain _ _).mpr
    intro j
    by_cases eq : j=i
    · subst j
      rw [active]
      exact L.forward _ _ branch
    · rw [inactive s eq]
      by_cases take : none∈s
      · simpa [take,pp,Flow] using (path_parity (N j) (by simp) (route j eq)).1
      · simp [take,pp,Flow,moment]
  · intro s t p sub f
    have branches := (series_flow N xy chain t p).mp f
    have inside (j) : privateFiber t j ⊆ privateFiber (s.biUnion gr) j :=
      fun _ h => mem_privateFiber.mpr (sub (mem_privateFiber.mp h))
    have main := inside i
    rw [active] at main
    obtain ⟨z,zs,az,zf⟩ := L.backward _ _ _ main (branches i)
    have outside (j) (ne : j≠i) :
        (p=0 ∧ privateFiber t j=∅) ∨ (p=1 ∧ privateFiber t j=R j) := by
      have hit := inside j
      rw [inactive s ne] at hit
      have subset : privateFiber t j⊆R j := by
        by_cases t0 : none∈s
        · simpa [t0] using hit
        · exact (show privateFiber t j ⊆ ∅ by simpa [t0] using hit).trans (empty_subset _)
      exact flow_in_path (by simp) (route j ne) subset (branches j)
    have useStem (one : p=1) : none∈s := by
      have all := (outside o oi).resolve_left (by simp [one])
      obtain ⟨b,hb⟩ := (route o oi).1.1
      have has := (inside o) (all.2.symm ▸ hb)
      by_contra no
      simp [inactive s oi,no] at has
    refine ⟨addParity z p,?_,?_,?_⟩
    · rintro (_|e) h
      · exact useStem ((none_addParity ..).mp h)
      · exact mem_eraseNone.mp (zs ((in_addParity ..).mp h))
    · ext ⟨j,b⟩
      rw [←mem_privateFiber (s:=t)]
      by_cases eq : j=i
      · subst j
        rw [series_active i L.group R,erase_addParity,az]
      · rw [series_inactive i L.group R _ eq,none_addParity]
        rcases outside j eq with ⟨hp,h⟩|⟨hp,h⟩ <;> simp [hp,h]
    · apply (stem_flow ..).mpr
      refine ⟨?_,by simpa using zf⟩
      rcases (show ∀ w : ZMod 2,w=0 ∨ w=1 by decide) p with rfl|rfl <;> simp

end DistinctCycleLengths.Structure
