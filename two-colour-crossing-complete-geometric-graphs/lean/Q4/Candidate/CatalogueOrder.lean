import Q4.Candidate.EffectivePlacement

/-! The deterministic label numbering enumerates precisely the public copy
catalogue, in its explicit order. This identifies the list used by the grid
algorithm without relying on an arbitrary finite-type enumeration. -/
namespace Q4.Candidate.CatalogueOrder
open Q4.Candidate.ConvexSeparation Q4.Candidate.ProgramCount
open Q4.Candidate.ProgramCatalog Q4.Candidate.EffectivePlacement

set_option synthInstance.maxSize 1000 in
theorem labelEquiv_symm_get {S : ℕ} (d : Recipe S) (gaps : ℕ)
    (i : Fin (Fintype.card (Label d gaps))) :
    (labelEquiv d gaps).symm i =
      (ComputedRecipe.labels d gaps).get
        ⟨i.val,by rw [ComputedRecipe.labels_length]; exact i.isLt⟩ := by
  rfl

theorem prototypeList_labels {S : ℕ} (d : Recipe S) (gaps : ℕ)
    (f : Label d gaps → Point) :
    prototypeList f (labelEquiv d gaps)=(ComputedRecipe.labels d gaps).map f := by
  apply List.ext_getElem
  · simp [prototypeList,ComputedRecipe.labels_length]
  · intro i hi hj
    simp only [prototypeList,List.getElem_ofFn,List.getElem_map]
    rw [labelEquiv_symm_get]
    rfl

#print axioms labelEquiv_symm_get
#print axioms prototypeList_labels
end Q4.Candidate.CatalogueOrder
