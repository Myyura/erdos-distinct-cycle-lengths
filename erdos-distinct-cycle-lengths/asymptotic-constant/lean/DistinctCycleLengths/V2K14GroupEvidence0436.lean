module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R436
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 298), (279, 275), (329, 333), (279, 278), (312, 314), (316, 316), (343, 339), (304, 304), (304, 307), (272, 275), (345, 349), (329, 333)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1199),[3]⟩,
  ⟨(1223,1225),[26]⟩,
  ⟨(1224,1232),[8]⟩,
  ⟨(1232,1236),[1]⟩,
  ⟨(1471,1474),[14]⟩,
  ⟨(1480,1488),[18]⟩,
  ⟨(1551,1555),[7]⟩,
  ⟨(1556,1561),[16]⟩,
  ⟨(1598,1609),[25]⟩,
  ⟨(1605,1612),[6]⟩,
  ⟨(1609,1617),[0]⟩,
  ⟨(1625,1629),[2]⟩,
  ⟨(1832,1840),[10]⟩,
  ⟨(1839,1843),[19]⟩,
  ⟨(1870,1885),[5]⟩,
  ⟨(1874,1875),[22]⟩,
  ⟨(2088,2089),[11]⟩,
  ⟨(2120,2128),[20]⟩,
  ⟨(2140,2147),[23]⟩,
  ⟨(2146,2164),[27]⟩,
  ⟨(2147,2150),[4]⟩,
  ⟨(2162,2176),[28]⟩,
  ⟨(2171,2178),[12]⟩,
  ⟨(2191,2195),[9]⟩,
  ⟨(2447,2451),[21]⟩,
  ⟨(2470,2489),[13]⟩,
  ⟨(2491,2492),[15]⟩,
  ⟨(2541,2550),[17]⟩,
  ⟨(2549,2560),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R436
