module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1139
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(258, 260), (279, 283), (300, 300), (309, 311), (266, 268), (299, 306), (316, 314), (326, 338), (336, 322), (354, 356), (322, 319), (295, 288)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1192),[2]⟩,
  ⟨(1204,1227),[14]⟩,
  ⟨(1221,1227),[3]⟩,
  ⟨(1230,1246),[8]⟩,
  ⟨(1413,1414),[0]⟩,
  ⟨(1438,1439),[7]⟩,
  ⟨(1484,1487),[1]⟩,
  ⟨(1486,1488),[21]⟩,
  ⟨(1571,1572),[5]⟩,
  ⟨(1591,1595),[25]⟩,
  ⟨(1617,1633),[19]⟩,
  ⟨(1623,1633),[28]⟩,
  ⟨(1791,1795),[6]⟩,
  ⟨(1825,1854),[17]⟩,
  ⟨(1840,1848),[9]⟩,
  ⟨(1845,1852),[22]⟩,
  ⟨(2060,2074),[15]⟩,
  ⟨(2089,2098),[10]⟩,
  ⟨(2119,2120),[4]⟩,
  ⟨(2130,2148),[16]⟩,
  ⟨(2138,2146),[24]⟩,
  ⟨(2143,2146),[11]⟩,
  ⟨(2165,2181),[18]⟩,
  ⟨(2174,2185),[13]⟩,
  ⟨(2399,2418),[20]⟩,
  ⟨(2445,2451),[12]⟩,
  ⟨(2454,2455),[23]⟩,
  ⟨(2457,2460),[27]⟩,
  ⟨(2472,2473),[26]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1139
