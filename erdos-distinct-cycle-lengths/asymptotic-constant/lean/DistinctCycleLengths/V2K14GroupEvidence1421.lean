module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1421
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 254), (298, 318), (281, 282), (261, 262), (304, 317), (345, 341), (301, 314), (285, 310), (308, 321), (313, 314), (360, 337), (309, 310)]
def word : Nat → Nat := fun i => (masks0_53[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1214),[11]⟩,
  ⟨(1208,1248),[20]⟩,
  ⟨(1209,1251),[15]⟩,
  ⟨(1226,1239),[1]⟩,
  ⟨(1413,1418),[16]⟩,
  ⟨(1426,1433),[3]⟩,
  ⟨(1471,1488),[7]⟩,
  ⟨(1485,1490),[0]⟩,
  ⟨(1548,1572),[9]⟩,
  ⟨(1567,1579),[2]⟩,
  ⟨(1599,1623),[24]⟩,
  ⟨(1623,1635),[14]⟩,
  ⟨(1768,1834),[23]⟩,
  ⟨(1806,1817),[13]⟩,
  ⟨(1841,1852),[17]⟩,
  ⟨(1847,1879),[4]⟩,
  ⟨(2077,2108),[26]⟩,
  ⟨(2080,2113),[19]⟩,
  ⟨(2098,2136),[18]⟩,
  ⟨(2118,2144),[5]⟩,
  ⟨(2118,2175),[22]⟩,
  ⟨(2154,2175),[12]⟩,
  ⟨(2154,2192),[28]⟩,
  ⟨(2169,2195),[21]⟩,
  ⟨(2399,2426),[25]⟩,
  ⟨(2407,2465),[8]⟩,
  ⟨(2421,2430),[27]⟩,
  ⟨(2421,2442),[10]⟩,
  ⟨(2469,2490),[6]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1421
