module
public import DistinctCycleLengths.V2FixedBitSource
public import Mathlib.Data.List.Nodup

/-! Assemble short kernel checks of consecutive bins. A strict
ordering of their scalar codes certifies distinct endpoints. -/
@[expose] public section
namespace DistinctCycleLengths.FixedBitSlice
open V2K14.Ledger

theorem all_piece {α : Type} (xs : List α) (p : α→Bool) (offset size : Nat)
    (head : ((xs.drop offset).take size).all p)
    (tail : (xs.drop (offset+size)).all p) : (xs.drop offset).all p := by
  rw [←List.take_append_drop size (xs.drop offset),List.all_append,List.drop_drop]
  simpa [head,Nat.add_comm] using tail

def keyCode (base : Nat) (p : Nat × Nat) := base*p.1+p.2

def orderedKeys (base : Nat) (gs : List SlotGroup) : Prop :=
  ((gs.map SlotGroup.ends).map (keyCode base)).IsChain (· < ·)

theorem distinct_keys (base : Nat) (gs : List SlotGroup) (h : orderedKeys base gs) :
    (gs.map SlotGroup.ends).Nodup := by
  apply List.Nodup.of_map (keyCode base)
  exact h.pairwise.imp (fun lt => Nat.ne_of_lt lt)

end DistinctCycleLengths.FixedBitSlice
