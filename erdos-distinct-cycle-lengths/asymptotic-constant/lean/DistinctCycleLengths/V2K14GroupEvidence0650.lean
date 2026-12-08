module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R650
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(331, 327), (272, 269), (352, 346), (315, 311), (285, 282), (285, 282), (349, 344), (268, 264), (269, 266), (325, 320), (334, 328), (323, 317)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1192),[8]⟩,
  ⟨(1194,1211),[26]⟩,
  ⟨(1206,1222),[1]⟩,
  ⟨(1217,1234),[3]⟩,
  ⟨(1453,1471),[14]⟩,
  ⟨(1457,1479),[25]⟩,
  ⟨(1467,1487),[16]⟩,
  ⟨(1568,1591),[18]⟩,
  ⟨(1591,1616),[6]⟩,
  ⟨(1594,1616),[7]⟩,
  ⟨(1604,1630),[2]⟩,
  ⟨(1616,1640),[0]⟩,
  ⟨(1771,1795),[22]⟩,
  ⟨(1818,1844),[10]⟩,
  ⟨(1838,1865),[19]⟩,
  ⟨(1885,1912),[5]⟩,
  ⟨(2007,2033),[23]⟩,
  ⟨(2110,2143),[28]⟩,
  ⟨(2119,2146),[11]⟩,
  ⟨(2120,2151),[20]⟩,
  ⟨(2122,2153),[27]⟩,
  ⟨(2133,2162),[12]⟩,
  ⟨(2141,2170),[4]⟩,
  ⟨(2146,2176),[9]⟩,
  ⟨(2415,2449),[15]⟩,
  ⟨(2439,2473),[24]⟩,
  ⟨(2480,2517),[21]⟩,
  ⟨(2497,2534),[13]⟩,
  ⟨(2519,2557),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R650
