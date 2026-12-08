module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R934
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(141, 140), (160, 164), (179, 176), (136, 132), (141, 140), (156, 156), (162, 162), (158, 156), (155, 154), (132, 132), (157, 156), (154, 156)]
def word : Nat → Nat := fun i => (masks0_67[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1200),[1, 6]⟩,
  ⟨(1204,1222),[7]⟩,
  ⟨(1208,1214),[26]⟩,
  ⟨(1432,1442),[19]⟩,
  ⟨(1480,1496),[16]⟩,
  ⟨(1488,1496),[8]⟩,
  ⟨(1496,1502),[14]⟩,
  ⟨(1548,1554),[0]⟩,
  ⟨(1578,1580),[3]⟩,
  ⟨(1612,1616),[22]⟩,
  ⟨(1624,1628),[2]⟩,
  ⟨(1768,1776),[4]⟩,
  ⟨(1796,1816),[18]⟩,
  ⟨(1844,1856),[9]⟩,
  ⟨(1880,1884),[25]⟩,
  ⟨(2064,2078),[13]⟩,
  ⟨(2072,2076),[21]⟩,
  ⟨(2080,2084),[11]⟩,
  ⟨(2108,2120),[27]⟩,
  ⟨(2124,2136),[5]⟩,
  ⟨(2128,2130),[10]⟩,
  ⟨(2156,2174),[24]⟩,
  ⟨(2188,2190),[28]⟩,
  ⟨(2420,2426),[12]⟩,
  ⟨(2436,2450),[20]⟩,
  ⟨(2454,2456),[23]⟩,
  ⟨(2468,2486),[17]⟩,
  ⟨(2484,2492),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R934
