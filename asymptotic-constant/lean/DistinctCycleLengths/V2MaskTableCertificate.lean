module
public import DistinctCycleLengths.V2MaskTable
public import DistinctCycleLengths.V2MaskIndependence

/-! A bit-parallel certificate can supply the complete ordered mask list
used by the affine row verifier. The comparison is made on genuine cycles
after decoding bounded edge masks. -/
@[expose] public section
namespace DistinctCycleLengths.V2MaskGraph.Columns
open Finset Mesh V2XorCatalogue V2CutCatalogue

theorem table_words (a : Spectrum) (top : a.topologyOK) (tape : ℕ)
    (selected : a.masks = select (span a.generators) tape)
    (check : tape = acceptance (2^(span a.generators).length-1) (table a.generators) a.masks) :
    a.wordsOK := by
  have sound := table_suffices a top tape selected check
  let fs := a.generators
  have facts := top
  simp only [Spectrum.topologyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at facts
  have bound := Spectrum.span_bound _ (fun p hp => (facts.1.2 p hp).2)
  have expected := scoped_circuits _ _ _ facts.1.1 fs
    (fun p hp => (facts.1.2 p hp).1) facts.2 bound
  have same := sound.trans expected.symm
  let pred := eligible a.masks
  have cut : a.masks = (span fs).filter pred := by
    refine selected.trans (select_eq _ _ _ ?_)
    intro i hi
    rw [check]
    apply acceptance_bit _ _ _ _ hi (bound _ (List.getElem_mem ..))
    intro v hv
    exact bound v (select_mem tape v (selected ▸ hv))
  rw [show a.wordsOK = (a.masks == (span fs).filter (scopedTest fs)) from rfl,
    beq_iff_eq,cut]
  apply List.filter_congr
  intro w hw
  apply Bool.eq_iff_iff.mpr
  have member (p : ℕ → Bool) :
      decode a.shape.endpoints.length w ∈ (((span fs).filter p).map (decode a.shape.endpoints.length)).toFinset ↔ p w := by
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨v,⟨hv,vp⟩,same⟩
      exact (decode_injective_of_lt (bound v hv) (bound w hw) same) ▸ vp
    · intro yes
      exact ⟨w,⟨hw,yes⟩,rfl⟩
  rw [← member pred,← member (scopedTest fs),← cut,same]

def tableVerified (a : Spectrum) (top : a.topologyOK) (tape : ℕ)
    (chords : (a.generators.map Prod.fst).Nodup)
    (selected : a.masks = select (span a.generators) tape)
    (check : tape = acceptance (2^(span a.generators).length-1) (table a.generators) a.masks) :
    Spectrum.Verified :=
  a.checked top (table_words a top tape selected check) chords

end DistinctCycleLengths.V2MaskGraph.Columns
