module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1241
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 356), (284, 280), (315, 320), (321, 344), (278, 272), (254, 240), (341, 344), (268, 268), (254, 272), (346, 328), (326, 284), (342, 336)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1199),[3]⟩,
  ⟨(1192,1230),[1]⟩,
  ⟨(1195,1224),[8]⟩,
  ⟨(1209,1212),[26]⟩,
  ⟨(1400,1444),[25]⟩,
  ⟨(1408,1447),[16]⟩,
  ⟨(1469,1488),[14]⟩,
  ⟨(1532,1609),[6]⟩,
  ⟨(1564,1608),[2]⟩,
  ⟨(1573,1636),[7]⟩,
  ⟨(1592,1616),[18]⟩,
  ⟨(1618,1628),[0]⟩,
  ⟨(1716,1724),[22]⟩,
  ⟨(1800,1861),[5]⟩,
  ⟨(1869,1872),[10]⟩,
  ⟨(1892,1896),[19]⟩,
  ⟨(2022,2024),[23]⟩,
  ⟨(2084,2120),[12]⟩,
  ⟨(2088,2135),[28]⟩,
  ⟨(2096,2138),[20]⟩,
  ⟨(2116,2119),[9]⟩,
  ⟨(2142,2164),[11]⟩,
  ⟨(2145,2152),[27]⟩,
  ⟨(2156,2187),[4]⟩,
  ⟨(2356,2378),[24]⟩,
  ⟨(2403,2404),[15]⟩,
  ⟨(2480,2500),[13]⟩,
  ⟨(2492,2509),[17]⟩,
  ⟨(2540,2570),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1241
