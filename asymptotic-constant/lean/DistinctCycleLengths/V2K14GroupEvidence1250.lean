module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1250
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 326), (338, 324), (296, 310), (258, 280), (268, 270), (252, 290), (349, 323), (300, 302), (253, 238), (337, 327), (322, 328), (336, 333)]
def word : Nat → Nat := fun i => (masks0_45[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1184,1190),[8]⟩,
  ⟨(1184,1211),[2]⟩,
  ⟨(1186,1226),[14]⟩,
  ⟨(1227,1243),[3]⟩,
  ⟨(1416,1417),[25]⟩,
  ⟨(1446,1453),[21]⟩,
  ⟨(1447,1448),[7]⟩,
  ⟨(1528,1548),[28]⟩,
  ⟨(1560,1570),[19]⟩,
  ⟨(1576,1627),[0]⟩,
  ⟨(1581,1603),[1]⟩,
  ⟨(1612,1642),[5]⟩,
  ⟨(1702,1729),[9]⟩,
  ⟨(1821,1849),[17]⟩,
  ⟨(1830,1872),[22]⟩,
  ⟨(1894,1895),[6]⟩,
  ⟨(2002,2039),[11]⟩,
  ⟨(2095,2119),[10]⟩,
  ⟨(2100,2125),[18]⟩,
  ⟨(2101,2117),[24]⟩,
  ⟨(2113,2159),[16]⟩,
  ⟨(2134,2150),[13]⟩,
  ⟨(2137,2154),[15]⟩,
  ⟨(2167,2182),[4]⟩,
  ⟨(2375,2384),[23]⟩,
  ⟨(2412,2413),[12]⟩,
  ⟨(2438,2503),[27]⟩,
  ⟨(2453,2507),[26]⟩,
  ⟨(2489,2500),[20]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1250
