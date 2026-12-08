module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R424
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 300), (277, 276), (320, 316), (297, 296), (306, 308), (302, 308), (351, 356), (269, 268), (295, 300), (290, 292), (327, 332), (352, 352)]
def word : Nat → Nat := fun i => (masks0_69[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1189,1192),[3]⟩,
  ⟨(1205,1216),[26]⟩,
  ⟨(1208,1216),[1]⟩,
  ⟨(1250,1256),[8]⟩,
  ⟨(1443,1448),[14]⟩,
  ⟨(1472,1474),[18]⟩,
  ⟨(1501,1512),[16]⟩,
  ⟨(1545,1560),[25]⟩,
  ⟨(1561,1568),[7]⟩,
  ⟨(1622,1640),[6]⟩,
  ⟨(1627,1632),[0, 2]⟩,
  ⟨(1814,1824),[22]⟩,
  ⟨(1843,1856),[5]⟩,
  ⟨(1846,1856),[10]⟩,
  ⟨(1865,1872),[19]⟩,
  ⟨(2086,2088),[20]⟩,
  ⟨(2099,2112),[23]⟩,
  ⟨(2110,2128),[11]⟩,
  ⟨(2130,2136),[27, 28]⟩,
  ⟨(2168,2192),[12]⟩,
  ⟨(2173,2184),[9]⟩,
  ⟨(2176,2192),[4]⟩,
  ⟨(2461,2472),[21]⟩,
  ⟨(2468,2488),[24]⟩,
  ⟨(2474,2480),[15]⟩,
  ⟨(2481,2496),[13]⟩,
  ⟨(2516,2528),[17]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R424
