module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R52
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(172, 172), (156, 153), (150, 153), (170, 173), (148, 151), (154, 156), (130, 130), (156, 160), (156, 152), (154, 151), (138, 135), (140, 139)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1192),[26]⟩,
  ⟨(1222,1228),[1]⟩,
  ⟨(1226,1228),[3]⟩,
  ⟨(1228,1230),[8]⟩,
  ⟨(1420,1428),[2]⟩,
  ⟨(1422,1432),[6]⟩,
  ⟨(1480,1490),[0]⟩,
  ⟨(1484,1488),[25]⟩,
  ⟨(1532,1550),[16]⟩,
  ⟨(1556,1560),[7]⟩,
  ⟨(1604,1618),[18]⟩,
  ⟨(1616,1628),[14]⟩,
  ⟨(1796,1808),[19]⟩,
  ⟨(1804,1808),[22]⟩,
  ⟨(1832,1836),[5]⟩,
  ⟨(1848,1864),[10]⟩,
  ⟨(2086,2100),[28]⟩,
  ⟨(2094,2096),[9]⟩,
  ⟨(2096,2100),[12]⟩,
  ⟨(2104,2108),[4]⟩,
  ⟨(2144,2152),[20]⟩,
  ⟨(2152,2156),[27]⟩,
  ⟨(2164,2166),[23]⟩,
  ⟨(2174,2184),[11]⟩,
  ⟨(2408,2418),[24]⟩,
  ⟨(2408,2430),[15]⟩,
  ⟨(2420,2436),[17]⟩,
  ⟨(2426,2432),[21]⟩,
  ⟨(2462,2468),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R52
