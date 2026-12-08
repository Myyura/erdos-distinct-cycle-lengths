module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1485
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 299), (282, 282), (334, 338), (307, 300), (304, 297), (261, 264), (338, 339), (274, 269), (285, 280), (330, 326), (288, 292), (341, 349)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1165,1170),[1]⟩,
  ⟨(1207,1210),[3]⟩,
  ⟨(1214,1227),[26]⟩,
  ⟨(1226,1237),[8]⟩,
  ⟨(1414,1415),[14]⟩,
  ⟨(1422,1434),[16]⟩,
  ⟨(1449,1454),[25]⟩,
  ⟨(1532,1536),[18]⟩,
  ⟨(1555,1556),[7]⟩,
  ⟨(1558,1570),[6]⟩,
  ⟨(1583,1600),[2]⟩,
  ⟨(1608,1622),[0]⟩,
  ⟨(1772,1774),[22]⟩,
  ⟨(1794,1802),[10]⟩,
  ⟨(1808,1816),[5]⟩,
  ⟨(1880,1894),[19]⟩,
  ⟨(2038,2040),[23]⟩,
  ⟨(2090,2094),[11]⟩,
  ⟨(2098,2113),[12]⟩,
  ⟨(2104,2119),[20]⟩,
  ⟨(2128,2138),[9]⟩,
  ⟨(2134,2136),[28]⟩,
  ⟨(2147,2156),[4]⟩,
  ⟨(2158,2159),[27]⟩,
  ⟨(2375,2378),[24]⟩,
  ⟨(2434,2450),[17]⟩,
  ⟨(2437,2448),[13]⟩,
  ⟨(2438,2441),[15]⟩,
  ⟨(2451,2456),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1485
