module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R370
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 305), (288, 289), (329, 330), (297, 297), (272, 273), (329, 330), (341, 342), (268, 269), (305, 305), (288, 289), (337, 338), (329, 330)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1202,1205),[1, 26]⟩,
  ⟨(1203,1205),[8]⟩,
  ⟨(1234,1238),[3]⟩,
  ⟨(1487,1490),[14, 18]⟩,
  ⟨(1503,1507),[16]⟩,
  ⟨(1568,1572),[25]⟩,
  ⟨(1576,1580),[0]⟩,
  ⟨(1577,1579),[7]⟩,
  ⟨(1624,1629),[2, 6]⟩,
  ⟨(1795,1800),[19]⟩,
  ⟨(1860,1865),[5, 22]⟩,
  ⟨(1861,1864),[10]⟩,
  ⟨(2079,2085),[20]⟩,
  ⟨(2096,2101),[23, 27]⟩,
  ⟨(2144,2150),[28]⟩,
  ⟨(2152,2158),[4]⟩,
  ⟨(2153,2157),[11]⟩,
  ⟨(2169,2174),[9, 12]⟩,
  ⟨(2453,2459),[21]⟩,
  ⟨(2453,2460),[15]⟩,
  ⟨(2486,2492),[24]⟩,
  ⟨(2519,2524),[13]⟩,
  ⟨(2535,2541),[17]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R370
