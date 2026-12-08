module
public import DistinctCycleLengths.V2FixedBitCuts
public import DistinctCycleLengths.V2RawSpectraSound
public import DistinctCycleLengths.V2RawCube
public import Mathlib.Data.List.Perm.Subperm

/-! The finite cut tape contains a distinct position for every true
cycle of the verified fundamental basis. Surviving extra positions are
allowed in an upper bound on occupied interval measure. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open RawBasis V2MaskGraph V2XorCatalogue Finset

def ShapeWord (a : Shape) (j : Nat) := ((words a.basis)[j]?).getD 0

def livePositions (rank tape : Nat) := (List.range (2^rank)).filter tape.testBit

theorem raw_generators (a : Shape) (h : a.checked) :
    (a.generators h).map (fun p => (p.1.val,p.2)) = a.basis := by
  simp only [Shape.generators,List.map_map,Function.comp_def]
  apply List.ext_getElem <;> simp

theorem column_word (a : Shape) (h : a.checked) (j e : Nat) (hj : j<2^a.basis.length) :
    (column e a.basis).testBit j = (ShapeWord a j).testBit e := by
  have ok : j<(words a.basis).length := words_length a.basis ▸ hj
  have span_eq : words a.basis = span (a.generators h) := by
    rw [←raw_generators a h,words_map]
  have eq : column e a.basis = Columns.column e (a.generators h) :=
    (congrArg (column e) (raw_generators a h).symm).trans (column_map _ _)
  rw [eq,Columns.column_bit _ _ _ (span_eq ▸ ok)]
  unfold ShapeWord
  rw [List.getElem?_eq_getElem ok]
  simp only [Option.getD_some]
  congr 2
  exact span_eq.symm

theorem masks_subperm_of_kept (a : Shape) (h : a.checked) (distinct : (a.basis.map Prod.fst).Nodup)
    (tape : Nat) (keepCycle : ∀j<2^a.basis.length,
      decode a.edges.length (ShapeWord a j) ∈ Mesh.cycles a.layout.graph → tape.testBit j=true) :
    List.Subperm (a.complete h distinct).data.masks
      ((livePositions a.basis.length tape).map (ShapeWord a)) := by
  let verified := a.complete h distinct
  apply List.Nodup.subperm verified.distinct
  intro w hw
  have full := verified.data.sound verified.topology verified.words
  have realCycle : decode a.edges.length w ∈ Mesh.cycles a.layout.graph := by
    change _ ∈ Mesh.cycles verified.data.shape.graph
    rw [← full]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hw)
  have hw' : w∈(span (a.generators h)).filter (scopedTest (a.generators h)) := hw
  have inSpan := (List.mem_filter.mp hw').1
  have span_eq : words a.basis = span (a.generators h) := by rw [←raw_generators a h,words_map]
  rw [←span_eq] at inSpan
  obtain ⟨j,hj,word⟩ := List.mem_iff_getElem.mp inSpan
  have inRange : j<2^a.basis.length := words_length a.basis ▸ hj
  have value : ShapeWord a j=w := by simp [ShapeWord,List.getElem?_eq_getElem hj,word]
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr inRange,
    keepCycle j inRange (value ▸ realCycle)⟩,value⟩

theorem masks_subperm (a : Shape) (h : a.checked) (distinct : (a.basis.map Prod.fst).Nodup)
    (cols : Fin a.edges.length → Nat) (actual : ∀e,cols e=column e.val a.basis)
    (ss : Array Nat) (tape : Nat) (bound : tape=keep (2^(2^a.basis.length)-1)
      (labelled a.layout.graph cols) ss) :
    List.Subperm (a.complete h distinct).data.masks
      ((livePositions a.basis.length tape).map (ShapeWord a)) := by
  apply masks_subperm_of_kept a h distinct tape
  intro j inRange realCycle
  have bit : (2^(2^a.basis.length)-1).testBit j = true := by simp [inRange]
  have edges (e : Fin a.edges.length) : (cols e).testBit j = true ↔ e∈decode a.edges.length (ShapeWord a j) := by
    simp [actual,column_word a h j e.val inRange,decode]
  have kept := cycle_kept a.layout.graph cols _ realCycle ss j _ bit edges
  exact bound ▸ kept

end DistinctCycleLengths.FixedBitSlice
