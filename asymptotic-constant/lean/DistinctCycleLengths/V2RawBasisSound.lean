module
public import DistinctCycleLengths.V2RawBasis
public import DistinctCycleLengths.V2MaskTableCertificate
import all DistinctCycleLengths.MeshSubdivisionBasic

/-! The integer tree cuts, parity checks and chord projections certify
the fundamental binary cycle space for the actual labelled multigraph. -/
@[expose] public section
namespace DistinctCycleLengths.RawBasis.Shape
open V2MaskGraph V2CutCatalogue V2XorCatalogue Mesh Mesh.EarCount Mesh.Subdivision Finset

theorem basis_facts (a : RawBasis.Shape) (h : a.checked) {p : ℕ × ℕ} (hp : p ∈ a.basis) :
    (p.1 < a.edges.length ∧ p.2 < 2^a.edges.length) ∧
      (∀ v < a.lastVertex+1, a.degree p.2 v % 2 = 0) ∧
      (∀ e < a.edges.length, (p.2.testBit e && decide (a.lastVertex ≤ e)) = (e == p.1)) := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true] at h
  have ok := h.1.2 p hp
  simp only [generator,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

abbrev layout (a : RawBasis.Shape) : Layout := ⟨a.lastVertex,a.edges⟩

def generators (a : RawBasis.Shape) (h : a.checked) : List (Fin a.edges.length × ℕ) :=
  a.basis.attach.map fun p => (⟨p.1.1,(basis_facts a h p.2).1.1⟩,p.1.2)

abbrev spectrum (a : RawBasis.Shape) (h : a.checked) (masks : List ℕ) : Spectrum :=
  ⟨a.layout,a.shores,a.generators h,masks⟩

private theorem endpoint_eq (a : RawBasis.Shape) (e : Fin a.edges.length) :
    a.endpoint e.val = ((a.layout.graph e).1.val,(a.layout.graph e).2.val) := by
  simp [endpoint,layout,Layout.graph]

private theorem degree_eq (a : RawBasis.Shape) (w : ℕ) (v : Fin (a.lastVertex+1)) :
    Mesh.Subdivision.degree a.layout.graph (decode a.edges.length w) v = a.degree w v.val := by
  let f := a.degreeTerm w v.val
  have values : (List.range a.edges.length).map f =
      List.ofFn (fun i : Fin a.edges.length => f i.val) := by
    apply List.ext_getElem <;> simp
  rw [RawBasis.Shape.degree,values,Fin.sum_ofFn,Mesh.Subdivision.degree,decode,sum_filter]
  apply sum_congr rfl
  intro e _
  simp only [f,degreeTerm,endpoint_eq a e]
  simp [Fin.ext_iff]

theorem topology (a : RawBasis.Shape) (h : a.checked) (ws : List ℕ) :
    (a.spectrum h ws).topologyOK := by
  have checks := h
  simp only [checked,treeCuts,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at checks
  simp only [Spectrum.topologyOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e he f hf
    have cut := checks.1.1 e.val (mem_filter.mp he).2 f.val (mem_filter.mp hf).2
    have bit (v : Fin (a.lastVertex+1)) : decide (v ∈ sides a.shores e) =
        ((a.shores[e.val]?).getD 0).testBit v.val := by
      apply Bool.eq_iff_iff.mpr
      simp [sides,decode]
    change (decide ((a.layout.graph f).1 ∈ sides a.shores e) !=
      decide ((a.layout.graph f).2 ∈ sides a.shores e)) = true ↔ e=f
    rw [bit (a.layout.graph f).1,bit (a.layout.graph f).2]
    unfold cutBit at cut
    rw [endpoint_eq a f] at cut
    rw [cut,beq_iff_eq,Fin.ext_iff]
  · intro pair hp
    change pair ∈ a.basis.attach.map _ at hp
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
    have ok := basis_facts a h p.property
    refine ⟨⟨?_,?_⟩,ok.1.2⟩
    · intro v
      rw [boundary,degree_eq,ZMod.natCast_eq_zero_iff_even,Nat.even_iff]
      exact ok.2.1 v.val v.isLt
    · ext e
      have bit := ok.2.2 e.val e.isLt
      rw [mem_sdiff,mem_singleton]
      change e ∈ decode a.edges.length p.1.2 ∧ e ∉ tree a.lastVertex ↔ e = _
      simpa [decode,tree,Fin.ext_iff] using Bool.eq_iff_iff.mp bit
  · intro e he
    have off : ¬e.val < a.lastVertex := fun small => he (mem_filter.mpr ⟨mem_univ e,small⟩)
    have cover := checks.2 e.val e.isLt
    simp [off] at cover
    obtain ⟨w,hw⟩ := cover
    change e ∈ (a.generators h).map Prod.fst
    exact List.mem_map.mpr ⟨(e,w),List.mem_map.mpr ⟨⟨(e.val,w),hw⟩,by simp,rfl⟩,rfl⟩

theorem distinct_chords (a : Shape) (h : a.checked) (unique : (a.basis.map Prod.fst).Nodup) :
    ((a.generators h).map Prod.fst).Nodup := by
  have eq : (((a.generators h).map Prod.fst).map Fin.val) = a.basis.map Prod.fst := by
    simp only [generators,List.map_map,Function.comp_def]
    apply List.ext_getElem <;> simp
  exact List.Nodup.of_map Fin.val (eq ▸ unique)

/-- Every binary word is enumerated once. Filtering the fundamental
cycle space at the actual chords produces the complete affine spectrum. -/
def complete (a : Shape) (h : a.checked) (unique : (a.basis.map Prod.fst).Nodup) :
    Spectrum.Verified :=
  let chosen := (span (a.generators h)).filter (scopedTest (a.generators h))
  (a.spectrum h chosen).checked (a.topology h chosen) (by simp [Spectrum.wordsOK,spectrum,chosen])
    (a.distinct_chords h unique)

end DistinctCycleLengths.RawBasis.Shape
