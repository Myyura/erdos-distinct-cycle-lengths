module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1243
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 246), (243, 244), (243, 244), (303, 304), (313, 314), (320, 311), (321, 320), (315, 316), (303, 304), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316), (315, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1419,1424),[3, 7]⟩,
  ⟨(1421,1426),[15, 29]⟩,
  ⟨(1437,1440),[0, 1]⟩,
  ⟨(1561,1566),[18, 40]⟩,
  ⟨(1563,1568),[6, 50]⟩,
  ⟨(1579,1586),[13, 44]⟩,
  ⟨(1724,1730),[36]⟩,
  ⟨(1740,1744),[5]⟩,
  ⟨(1742,1746),[16]⟩,
  ⟨(1746,1752),[2]⟩,
  ⟨(1747,1751),[11, 43]⟩,
  ⟨(1864,1870),[19]⟩,
  ⟨(1881,1887),[31]⟩,
  ⟨(1883,1889),[8]⟩,
  ⟨(1890,1896),[56]⟩,
  ⟨(2353,2355),[33]⟩,
  ⟨(2354,2362),[22]⟩,
  ⟨(2357,2359),[23]⟩,
  ⟨(2368,2374),[17]⟩,
  ⟨(2370,2376),[4, 51]⟩,
  ⟨(2371,2375),[9]⟩,
  ⟨(2372,2378),[41]⟩,
  ⟨(2373,2377),[30]⟩,
  ⟨(2376,2384),[53]⟩,
  ⟨(2379,2381),[14, 46]⟩,
  ⟨(2494,2502),[39]⟩,
  ⟨(2513,2517),[27]⟩,
  ⟨(2515,2519),[48]⟩,
  ⟨(2671,2678),[20, 38]⟩,
  ⟨(2675,2682),[21, 37]⟩,
  ⟨(2677,2680),[24, 35]⟩,
  ⟨(2679,2688),[52]⟩,
  ⟨(2681,2682),[26, 32]⟩,
  ⟨(2681,2690),[42]⟩,
  ⟨(2683,2684),[10, 47, 49]⟩,
  ⟨(2685,2686),[28]⟩,
  ⟨(2697,2704),[54, 55]⟩,
  ⟨(2699,2702),[12, 45]⟩,
  ⟨(2817,2820),[25, 34]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 57 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 57 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1243
