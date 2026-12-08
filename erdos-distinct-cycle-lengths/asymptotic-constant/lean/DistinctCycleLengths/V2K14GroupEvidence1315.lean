module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1315
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 278), (327, 325), (304, 304), (291, 290), (333, 335), (332, 328), (276, 272), (279, 278), (318, 316), (326, 325), (334, 335), (340, 344)]
def word : Nat → Nat := fun i => (masks0_48[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1188,1190),[7]⟩,
  ⟨(1222,1227),[16]⟩,
  ⟨(1226,1233),[3]⟩,
  ⟨(1237,1238),[17]⟩,
  ⟨(1544,1548),[15]⟩,
  ⟨(1553,1554),[0]⟩,
  ⟨(1556,1561),[1]⟩,
  ⟨(1576,1586),[13]⟩,
  ⟨(1580,1586),[4]⟩,
  ⟨(1597,1598),[28]⟩,
  ⟨(1608,1610),[12]⟩,
  ⟨(1608,1615),[9]⟩,
  ⟨(1806,1815),[11]⟩,
  ⟨(1845,1846),[23]⟩,
  ⟨(1904,1906),[2]⟩,
  ⟨(1904,1908),[20]⟩,
  ⟨(2120,2127),[19]⟩,
  ⟨(2122,2124),[18]⟩,
  ⟨(2132,2140),[5]⟩,
  ⟨(2144,2155),[25]⟩,
  ⟨(2151,2154),[21]⟩,
  ⟨(2174,2178),[24]⟩,
  ⟨(2176,2184),[22]⟩,
  ⟨(2186,2189),[8]⟩,
  ⟨(2464,2470),[27]⟩,
  ⟨(2484,2490),[26]⟩,
  ⟨(2512,2514),[10]⟩,
  ⟨(2586,2587),[6, 14]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1315
