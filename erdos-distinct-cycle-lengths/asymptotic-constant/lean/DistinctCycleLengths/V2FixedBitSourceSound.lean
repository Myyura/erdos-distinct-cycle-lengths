module
public import DistinctCycleLengths.V2FixedBitSource
public import DistinctCycleLengths.V2FixedBitCatalogue
public import DistinctCycleLengths.V2FixedBitEndpoints

/-! Relate the executable zero-based graph and weight lists to their
typed edge-indexed Lean representations. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open RawBasis V2MaskGraph

theorem raw_arcs (a : Shape) : arcsOf a = labelled a.layout.graph (fun e => column e.val a.basis) := by
  unfold arcsOf labelled
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Layout.graph,Shape.layout]

theorem raw_terms (base : Nat) (ws : List (Nat × Nat)) (a : Shape) :
    codesOf base ws a=terms base ws (fun i => column i a.basis) := by
  unfold codesOf terms
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [radix]

def cutWitness (a : Shape) :=
  let cs := arcsOf a
  flood cs (a.lastVertex+1) (seeds (activeVertices (a.lastVertex+1) cs) (2^(2^a.basis.length)-1))

theorem full_tape (a : Shape) : fullTape a = keep (2^(2^a.basis.length)-1)
    (labelled a.layout.graph (fun e => column e.val a.basis)) (cutWitness a) := by
  rw [←raw_arcs]; rfl

end DistinctCycleLengths.FixedBitSlice
