module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1224
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 325), (266, 262), (266, 287), (266, 262), (266, 262), (266, 262), (266, 262), (266, 262), (266, 287), (324, 318), (311, 319), (266, 262), (266, 262), (324, 318), (324, 343)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1161,1167),[28, 43]⟩,
  ⟨(1167,1187),[29]⟩,
  ⟨(1180,1210),[2]⟩,
  ⟨(1187,1217),[0]⟩,
  ⟨(1641,1654),[18, 22]⟩,
  ⟨(1653,1654),[4, 5, 9, 32, 36]⟩,
  ⟨(1654,1703),[8]⟩,
  ⟨(1660,1661),[3, 7]⟩,
  ⟨(1684,1712),[42]⟩,
  ⟨(1692,1706),[15]⟩,
  ⟨(1699,1735),[27]⟩,
  ⟨(1712,1734),[30]⟩,
  ⟨(1719,1741),[1]⟩,
  ⟨(2215,2251),[13]⟩,
  ⟨(2231,2259),[16]⟩,
  ⟨(2238,2266),[26]⟩,
  ⟨(2244,2258),[31, 41]⟩,
  ⟨(2289,2290),[25, 45, 46, 50]⟩,
  ⟨(2289,2302),[39]⟩,
  ⟨(2289,2340),[21, 49]⟩,
  ⟨(2296,2297),[19, 20, 24, 44, 48]⟩,
  ⟨(2296,2309),[10, 33, 34, 38]⟩,
  ⟨(2296,2347),[23]⟩,
  ⟨(2302,2339),[35]⟩,
  ⟨(2309,2346),[6, 37]⟩,
  ⟨(2660,2670),[11]⟩,
  ⟨(2763,2783),[17, 52]⟩,
  ⟨(2776,2782),[14]⟩,
  ⟨(2783,2789),[12, 40]⟩,
  ⟨(2933,2944),[51]⟩,
  ⟨(2944,2983),[47]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1224
