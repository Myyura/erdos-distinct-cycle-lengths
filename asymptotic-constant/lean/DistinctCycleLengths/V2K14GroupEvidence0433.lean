module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R433
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 281), (320, 324), (308, 310), (272, 268), (282, 281), (312, 312), (324, 324), (316, 314), (310, 309), (264, 264), (314, 313), (358, 355)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1199),[1]⟩,
  ⟨(1204,1210),[3]⟩,
  ⟨(1211,1214),[26]⟩,
  ⟨(1213,1222),[8]⟩,
  ⟨(1437,1442),[18]⟩,
  ⟨(1488,1496),[16]⟩,
  ⟨(1492,1496),[7]⟩,
  ⟨(1499,1502),[14]⟩,
  ⟨(1551,1554),[0]⟩,
  ⟨(1568,1572),[6]⟩,
  ⟨(1603,1610),[25]⟩,
  ⟨(1624,1626),[2]⟩,
  ⟨(1761,1762),[5]⟩,
  ⟨(1806,1816),[19]⟩,
  ⟨(1850,1856),[10]⟩,
  ⟨(1890,1893),[22]⟩,
  ⟨(2071,2078),[12]⟩,
  ⟨(2074,2076),[20]⟩,
  ⟨(2082,2084),[11]⟩,
  ⟨(2114,2120),[27]⟩,
  ⟨(2129,2130),[9]⟩,
  ⟨(2141,2142),[4]⟩,
  ⟨(2176,2180),[23]⟩,
  ⟨(2189,2190),[28]⟩,
  ⟨(2412,2420),[13]⟩,
  ⟨(2443,2450),[21]⟩,
  ⟨(2444,2448),[24]⟩,
  ⟨(2477,2486),[17]⟩,
  ⟨(2488,2492),[15]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R433
