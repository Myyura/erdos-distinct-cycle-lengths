module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R649
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 326), (272, 268), (353, 347), (313, 310), (284, 281), (284, 281), (349, 344), (268, 264), (268, 265), (325, 320), (336, 329), (324, 318)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1174,1189),[8]⟩,
  ⟨(1193,1210),[26]⟩,
  ⟨(1204,1221),[1]⟩,
  ⟨(1216,1234),[3]⟩,
  ⟨(1449,1466),[14]⟩,
  ⟨(1457,1480),[25]⟩,
  ⟨(1465,1485),[16]⟩,
  ⟨(1567,1588),[18]⟩,
  ⟨(1592,1612),[7]⟩,
  ⟨(1592,1618),[6]⟩,
  ⟨(1606,1634),[2]⟩,
  ⟨(1616,1639),[0]⟩,
  ⟨(1769,1794),[22]⟩,
  ⟨(1816,1842),[10]⟩,
  ⟨(1837,1863),[19]⟩,
  ⟨(1884,1911),[5]⟩,
  ⟨(2003,2029),[23]⟩,
  ⟨(2111,2146),[28]⟩,
  ⟨(2114,2140),[11]⟩,
  ⟨(2119,2151),[20]⟩,
  ⟨(2121,2151),[27]⟩,
  ⟨(2130,2159),[12]⟩,
  ⟨(2138,2167),[4]⟩,
  ⟨(2144,2175),[9]⟩,
  ⟨(2413,2447),[15]⟩,
  ⟨(2437,2471),[24]⟩,
  ⟨(2479,2516),[21]⟩,
  ⟨(2496,2532),[13]⟩,
  ⟨(2519,2556),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R649
