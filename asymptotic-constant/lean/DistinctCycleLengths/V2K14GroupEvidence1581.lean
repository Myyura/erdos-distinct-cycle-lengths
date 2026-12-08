module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1581
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 303), (302, 305), (296, 292), (343, 348), (271, 278), (329, 330), (277, 272), (323, 326), (303, 301), (300, 301), (340, 343), (269, 270)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1186,1197),[8]⟩,
  ⟨(1200,1203),[26]⟩,
  ⟨(1213,1229),[1]⟩,
  ⟨(1227,1228),[3]⟩,
  ⟨(1413,1415),[0]⟩,
  ⟨(1482,1484),[2]⟩,
  ⟨(1515,1516),[6]⟩,
  ⟨(1516,1519),[7]⟩,
  ⟨(1562,1570),[18]⟩,
  ⟨(1564,1570),[25]⟩,
  ⟨(1597,1612),[14]⟩,
  ⟨(1606,1625),[16]⟩,
  ⟨(1783,1795),[19]⟩,
  ⟨(1826,1830),[22]⟩,
  ⟨(1836,1847),[5]⟩,
  ⟨(1857,1870),[10]⟩,
  ⟨(2048,2059),[4]⟩,
  ⟨(2062,2071),[27]⟩,
  ⟨(2097,2113),[23]⟩,
  ⟨(2132,2139),[9]⟩,
  ⟨(2133,2138),[28]⟩,
  ⟨(2154,2160),[11]⟩,
  ⟨(2163,2173),[12]⟩,
  ⟨(2175,2193),[20]⟩,
  ⟨(2410,2421),[15]⟩,
  ⟨(2439,2445),[24]⟩,
  ⟨(2454,2468),[21]⟩,
  ⟨(2477,2484),[17]⟩,
  ⟨(2480,2488),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1581
