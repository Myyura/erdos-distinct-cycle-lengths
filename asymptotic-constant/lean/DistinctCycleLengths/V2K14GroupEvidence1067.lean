module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1067
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 254), (298, 318), (281, 282), (261, 262), (304, 317), (345, 341), (313, 314), (301, 314), (285, 310), (308, 321), (360, 337), (309, 310)]
def word : Nat → Nat := fun i => (masks0_72[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1214),[19]⟩,
  ⟨(1208,1248),[23]⟩,
  ⟨(1226,1239),[1]⟩,
  ⟨(1233,1251),[0]⟩,
  ⟨(1413,1418),[8]⟩,
  ⟨(1426,1433),[15]⟩,
  ⟨(1466,1485),[7]⟩,
  ⟨(1483,1488),[3]⟩,
  ⟨(1555,1567),[9]⟩,
  ⟨(1560,1572),[5]⟩,
  ⟨(1599,1623),[27]⟩,
  ⟨(1623,1635),[6]⟩,
  ⟨(1780,1834),[12]⟩,
  ⟨(1805,1806),[20]⟩,
  ⟨(1823,1879),[22]⟩,
  ⟨(1841,1876),[2]⟩,
  ⟨(2065,2108),[26]⟩,
  ⟨(2098,2136),[10]⟩,
  ⟨(2104,2113),[16]⟩,
  ⟨(2118,2144),[17]⟩,
  ⟨(2118,2175),[25]⟩,
  ⟨(2142,2192),[28]⟩,
  ⟨(2154,2175),[4]⟩,
  ⟨(2193,2195),[18]⟩,
  ⟨(2395,2465),[11]⟩,
  ⟨(2411,2426),[14]⟩,
  ⟨(2421,2430),[13]⟩,
  ⟨(2421,2442),[21]⟩,
  ⟨(2466,2469),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1067
