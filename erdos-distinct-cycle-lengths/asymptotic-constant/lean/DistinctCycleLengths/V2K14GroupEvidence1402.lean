module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1402
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 320), (278, 276), (306, 300), (294, 292), (302, 304), (257, 265), (310, 316), (283, 281), (270, 276), (373, 375), (334, 340), (328, 328)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1194,1200),[8]⟩,
  ⟨(1214,1216),[3]⟩,
  ⟨(1232,1240),[1]⟩,
  ⟨(1236,1248),[26]⟩,
  ⟨(1430,1434),[14]⟩,
  ⟨(1470,1482),[16]⟩,
  ⟨(1472,1490),[25]⟩,
  ⟨(1498,1504),[7]⟩,
  ⟨(1556,1560),[2]⟩,
  ⟨(1564,1568),[0]⟩,
  ⟨(1568,1574),[18]⟩,
  ⟨(1602,1624),[6]⟩,
  ⟨(1704,1714),[22]⟩,
  ⟨(1822,1832),[10]⟩,
  ⟨(1890,1896),[19]⟩,
  ⟨(1890,1904),[5]⟩,
  ⟨(2036,2050),[23]⟩,
  ⟨(2094,2104),[9]⟩,
  ⟨(2100,2120),[11]⟩,
  ⟨(2140,2168),[12]⟩,
  ⟨(2166,2184),[4]⟩,
  ⟨(2168,2170),[20]⟩,
  ⟨(2172,2176),[28]⟩,
  ⟨(2180,2184),[27]⟩,
  ⟨(2358,2362),[15]⟩,
  ⟨(2380,2402),[24]⟩,
  ⟨(2430,2442),[17]⟩,
  ⟨(2480,2496),[13]⟩,
  ⟨(2518,2528),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1402
