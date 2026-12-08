module
public import DistinctCycleLengths.V2K14MovingHistogramCore

/-! Base 2^96 is larger than the sum of every rounded charge. An interval
contributes units times the difference of its two endpoint powers. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger.MovingHistogram

abbrev digitBits : Nat := 96
abbrev radix : Nat := 2^digitBits

def roundedUnits (r : PackedRow) (g : SlotGroup) : Nat :=
  let den := r.massDen * 33323 * (g.ends.2 - g.ends.1)
  (10^23 * 16000000 * r.massNum * g.copies + den - 1) / den

def endpointWord (units lo hi : Nat) : Nat :=
  (units <<< (digitBits*hi)) - (units <<< (digitBits*lo))

def groupWord (r : PackedRow) (g : SlotGroup) : Nat × Nat :=
  let u := roundedUnits r g
  (u, endpointWord u g.ends.1 g.ends.2)

def sumWords (xs : List (Nat × Nat)) : Nat × Nat :=
  xs.foldl (fun a b => (a.1+b.1,a.2+b.2)) (0,0)

def rowWord (r : PackedRow) := sumWords (r.groups.map (groupWord r))
def blockWord (rs : List PackedRow) := sumWords (rs.map rowWord)

def readWord (xs : List Nat) : Nat := xs.foldr (fun lo hi => lo + (hi <<< 2048)) 0

abbrev Packet := Nat × Nat × Nat

def packets (rs : List PackedRow) : List Packet :=
  rs.flatMap fun r => r.chunks.map fun k => (r.massNum,r.massDen,k)

def packetWord (p : Packet) : Nat × Nat :=
  let r : PackedRow := ⟨p.1,p.2.1,[]⟩
  sumWords ((unpack 16 p.2.2).map (groupWord r))

def packetSum (ps : List Packet) := sumWords (ps.map packetWord)

def admissibleRow (n : Nat) (r : PackedRow) : Bool :=
  decide (0 < r.massDen) && r.groups.all (fun g => decide (g.ends.1 < g.ends.2 ∧ g.ends.2 ≤ n))

end DistinctCycleLengths.V2K14.Ledger.MovingHistogram
