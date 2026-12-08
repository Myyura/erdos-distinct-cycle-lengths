module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1249
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 350), (278, 256), (326, 341), (292, 322), (283, 296), (260, 312), (330, 341), (262, 258), (248, 268), (367, 320), (346, 278), (313, 312)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1198),[8]⟩,
  ⟨(1180,1217),[1]⟩,
  ⟨(1187,1207),[26]⟩,
  ⟨(1229,1231),[3]⟩,
  ⟨(1402,1498),[14]⟩,
  ⟨(1428,1429),[25]⟩,
  ⟨(1443,1466),[16]⟩,
  ⟨(1506,1622),[7]⟩,
  ⟨(1528,1593),[2]⟩,
  ⟨(1557,1591),[18]⟩,
  ⟨(1562,1640),[0]⟩,
  ⟨(1563,1616),[6]⟩,
  ⟨(1704,1776),[22]⟩,
  ⟨(1786,1787),[10]⟩,
  ⟨(1847,1849),[19]⟩,
  ⟨(1892,1897),[5]⟩,
  ⟨(1954,2052),[23]⟩,
  ⟨(2033,2140),[28]⟩,
  ⟨(2071,2154),[20]⟩,
  ⟨(2085,2169),[11]⟩,
  ⟨(2102,2103),[9]⟩,
  ⟨(2109,2145),[27]⟩,
  ⟨(2126,2137),[12]⟩,
  ⟨(2141,2187),[4]⟩,
  ⟨(2344,2438),[15]⟩,
  ⟨(2365,2444),[24]⟩,
  ⟨(2437,2498),[21]⟩,
  ⟨(2439,2514),[17]⟩,
  ⟨(2462,2503),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1249
