module
public import Init

/-! Native slot pairs and multiplicities in one moving certificate row.
A packed word uses fourteen bits per endpoint and twelve for multiplicity. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger

structure SlotGroup where
  ends : Nat × Nat
  copies : Nat
deriving DecidableEq, Repr

namespace MovingHistogram

def unpack : Nat → Nat → List SlotGroup
  | 0, _ => []
  | k+1, n => if n=0 then [] else
      ⟨(n % 16384, (n >>> 14) % 16384), (n >>> 28) % 4096⟩ :: unpack k (n >>> 40)

structure PackedRow where
  massNum : Nat
  massDen : Nat
  chunks : List Nat
deriving Inhabited

def PackedRow.groups (r : PackedRow) := r.chunks.flatMap (unpack 16)

end MovingHistogram
end DistinctCycleLengths.V2K14.Ledger
