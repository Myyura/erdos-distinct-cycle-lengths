module
public import DistinctCycleLengths.V2FixedBitArithmetic
public import DistinctCycleLengths.V2K14MovingHistogramCore

/-! Compact, directly executable input for the fixed affine catalogue.
The graph record supplies the labelled endpoints and fundamental edges. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open RawBasis V2K14.Ledger

def arcsOf (a : Shape) : List Arc :=
  a.edges.zipIdx.map (fun (p,i) =>
    ⟨p.1 % (a.lastVertex+1),p.2 % (a.lastVertex+1),column i a.basis⟩)

def fullTape (a : Shape) := candidateTape (a.lastVertex+1) (2^(2^a.basis.length)-1) (arcsOf a)

def codesOf (base : Nat) (ws : List (Nat × Nat)) (a : Shape) :=
  ws.zipIdx.map (fun (p,i) => (column i a.basis,p.1+base*p.2))

def summary (rank base : Nat) (columns : List Nat) (tape : Nat) (g : SlotGroup) :=
  occurrences rank base columns tape g.ends.1 g.ends.2==g.copies

end DistinctCycleLengths.FixedBitSlice
