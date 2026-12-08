module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R399
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(326, 329), (268, 269), (347, 346), (310, 313), (281, 283), (281, 283), (344, 344), (264, 264), (265, 267), (320, 320), (329, 326), (318, 316)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1179),[8]⟩,
  ⟨(1193,1195),[26]⟩,
  ⟨(1204,1207),[1]⟩,
  ⟨(1216,1218),[3]⟩,
  ⟨(1449,1458),[14]⟩,
  ⟨(1456,1457),[25]⟩,
  ⟨(1465,1469),[16]⟩,
  ⟨(1567,1572),[18]⟩,
  ⟨(1589,1592),[6]⟩,
  ⟨(1592,1599),[7]⟩,
  ⟨(1601,1606),[2]⟩,
  ⟨(1616,1618),[0]⟩,
  ⟨(1769,1773),[22]⟩,
  ⟨(1816,1820),[10]⟩,
  ⟨(1837,1840),[19]⟩,
  ⟨(1884,1887),[5]⟩,
  ⟨(2003,2011),[23]⟩,
  ⟨(2108,2111),[28]⟩,
  ⟨(2114,2125),[11]⟩,
  ⟨(2119,2121),[20]⟩,
  ⟨(2121,2125),[27]⟩,
  ⟨(2130,2136),[12]⟩,
  ⟨(2138,2144),[4]⟩,
  ⟨(2144,2148),[9]⟩,
  ⟨(2413,2418),[15]⟩,
  ⟨(2437,2442),[24]⟩,
  ⟨(2479,2481),[21]⟩,
  ⟨(2496,2500),[13]⟩,
  ⟨(2519,2521),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R399
