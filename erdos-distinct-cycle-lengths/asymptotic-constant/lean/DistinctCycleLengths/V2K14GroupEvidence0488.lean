module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R488
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 309), (311, 308), (311, 308), (311, 309), (189, 194), (204, 207), (204, 207), (311, 310), (311, 310), (311, 308), (311, 308), (311, 310), (311, 310), (311, 310), (311, 310)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1244),[41]⟩,
  ⟨(1234,1244),[15, 28]⟩,
  ⟨(1240,1244),[4, 9, 14]⟩,
  ⟨(1637,1638),[0, 1, 3, 7, 16, 19, 30, 35]⟩,
  ⟨(1650,1652),[2, 11, 44, 51]⟩,
  ⟨(2254,2259),[17, 22, 29, 32, 42, 43, 45, 48]⟩,
  ⟨(2258,2259),[6, 10, 12, 13, 24, 27, 34, 39]⟩,
  ⟨(2268,2274),[18, 25, 31, 38]⟩,
  ⟨(2270,2274),[5, 8, 46, 49]⟩,
  ⟨(2874,2881),[21, 26, 37, 40, 47, 50, 52, 53]⟩,
  ⟨(2888,2896),[20, 23, 33, 36]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R488
