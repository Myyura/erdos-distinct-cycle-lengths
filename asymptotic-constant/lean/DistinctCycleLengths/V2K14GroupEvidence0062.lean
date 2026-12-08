module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R62
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(141, 140), (160, 164), (154, 156), (136, 132), (141, 140), (156, 156), (162, 162), (158, 156), (155, 154), (132, 132), (157, 156), (179, 176)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1200),[1]⟩,
  ⟨(1204,1216),[3]⟩,
  ⟨(1204,1222),[8]⟩,
  ⟨(1208,1214),[26]⟩,
  ⟨(1432,1442),[18]⟩,
  ⟨(1480,1496),[16]⟩,
  ⟨(1488,1496),[7]⟩,
  ⟨(1496,1502),[14]⟩,
  ⟨(1548,1554),[0]⟩,
  ⟨(1564,1572),[6]⟩,
  ⟨(1596,1610),[25]⟩,
  ⟨(1624,1628),[2]⟩,
  ⟨(1760,1762),[5]⟩,
  ⟨(1796,1816),[19]⟩,
  ⟨(1844,1856),[10]⟩,
  ⟨(1890,1896),[22]⟩,
  ⟨(2064,2078),[12]⟩,
  ⟨(2072,2076),[20]⟩,
  ⟨(2080,2084),[11]⟩,
  ⟨(2108,2120),[27]⟩,
  ⟨(2128,2130),[9]⟩,
  ⟨(2140,2142),[4]⟩,
  ⟨(2172,2180),[23]⟩,
  ⟨(2188,2190),[28]⟩,
  ⟨(2404,2420),[13]⟩,
  ⟨(2436,2450),[21]⟩,
  ⟨(2440,2448),[24]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R62
