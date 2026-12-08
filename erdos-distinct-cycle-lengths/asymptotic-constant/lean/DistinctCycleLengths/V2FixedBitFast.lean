module
public import DistinctCycleLengths.V2FixedBitSource

/-! Count eight word positions in one table lookup. Larger columns
are bisected only until they reach a single byte. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open V2K14.Ledger

def byteTable : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def byteCount (x : Nat) := (byteTable >>> (4*(x%256)))%16

def countBytes : Nat → Nat → Nat
  | 0,x => byteCount x
  | k+1,x => if x=0 then 0 else
      let span := 2^(k+3)
      countBytes k (x%2^span) + countBytes k (x >>> span)

def fastCount (k x : Nat) := if k<3 then countTape k x else countBytes (k-3) x

def fastOccurrences (k base : Nat) (cs : List Nat) (tape a b : Nat) : Nat :=
  let forward := matchingBits cs (a+base*b) tape
  let reverse := if a=b then 0 else matchingBits cs (b+base*a) tape
  fastCount k (forward ||| reverse)

def fastSummary (rank base : Nat) (cs : List Nat) (tape : Nat) (g : SlotGroup) :=
  fastOccurrences rank base cs tape g.ends.1 g.ends.2==g.copies

end DistinctCycleLengths.FixedBitSlice
