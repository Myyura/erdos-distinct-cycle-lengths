module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R391
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 304), (302, 303), (294, 292), (348, 347), (272, 273), (336, 338), (278, 277), (326, 327), (304, 305), (302, 303), (336, 336), (272, 272)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1197),[8]⟩,
  ⟨(1210,1212),[26]⟩,
  ⟨(1214,1216),[1]⟩,
  ⟨(1234,1236),[3]⟩,
  ⟨(1418,1420),[0]⟩,
  ⟨(1480,1482),[2]⟩,
  ⟨(1524,1526),[6]⟩,
  ⟨(1525,1528),[7]⟩,
  ⟨(1573,1574),[18]⟩,
  ⟨(1574,1578),[25]⟩,
  ⟨(1616,1619),[14]⟩,
  ⟨(1618,1621),[16]⟩,
  ⟨(1798,1799),[19]⟩,
  ⟨(1840,1842),[22]⟩,
  ⟨(1844,1846),[5]⟩,
  ⟨(1866,1867),[10]⟩,
  ⟨(2066,2070),[4]⟩,
  ⟨(2074,2076),[27]⟩,
  ⟨(2116,2122),[23]⟩,
  ⟨(2133,2134),[9]⟩,
  ⟨(2136,2138),[28]⟩,
  ⟨(2174,2177),[11]⟩,
  ⟨(2176,2179),[12]⟩,
  ⟨(2180,2181),[20]⟩,
  ⟨(2428,2429),[15]⟩,
  ⟨(2450,2452),[24]⟩,
  ⟨(2468,2469),[21]⟩,
  ⟨(2493,2494),[17]⟩,
  ⟨(2496,2497),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R391
