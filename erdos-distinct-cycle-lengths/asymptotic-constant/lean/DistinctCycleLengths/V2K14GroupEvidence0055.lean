module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R55
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(152, 152), (151, 154), (147, 144), (174, 172), (136, 138), (168, 172), (139, 138), (163, 166), (152, 154), (151, 154), (168, 168), (136, 136)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1200),[8]⟩,
  ⟨(1210,1224),[26]⟩,
  ⟨(1214,1224),[1]⟩,
  ⟨(1234,1248),[3]⟩,
  ⟨(1416,1420),[0]⟩,
  ⟨(1480,1482),[2]⟩,
  ⟨(1520,1528),[7]⟩,
  ⟨(1524,1536),[6]⟩,
  ⟨(1574,1576),[18]⟩,
  ⟨(1574,1592),[25]⟩,
  ⟨(1616,1632),[14]⟩,
  ⟨(1618,1632),[16]⟩,
  ⟨(1798,1808),[19]⟩,
  ⟨(1840,1856),[22]⟩,
  ⟨(1844,1856),[5]⟩,
  ⟨(1866,1872),[10]⟩,
  ⟨(2066,2088),[4]⟩,
  ⟨(2074,2088),[27]⟩,
  ⟨(2116,2144),[23]⟩,
  ⟨(2134,2136),[9]⟩,
  ⟨(2136,2152),[28]⟩,
  ⟨(2174,2192),[11]⟩,
  ⟨(2176,2192),[12]⟩,
  ⟨(2180,2192),[20]⟩,
  ⟨(2428,2440),[15]⟩,
  ⟨(2450,2464),[24]⟩,
  ⟨(2468,2480),[21]⟩,
  ⟨(2494,2496),[17]⟩,
  ⟨(2496,2504),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R55
