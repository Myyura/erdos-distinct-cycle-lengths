module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R251
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 248), (235, 236), (231, 232), (311, 312), (319, 320), (319, 320), (311, 312), (319, 320), (309, 308), (321, 320), (319, 320), (319, 320), (319, 320), (319, 320), (319, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1413,1416),[7]⟩,
  ⟨(1415,1420),[0]⟩,
  ⟨(1424,1428),[3]⟩,
  ⟨(1426,1432),[15]⟩,
  ⟨(1430,1436),[1]⟩,
  ⟨(1432,1436),[29]⟩,
  ⟨(1585,1588),[6]⟩,
  ⟨(1587,1588),[50]⟩,
  ⟨(1587,1592),[13, 18]⟩,
  ⟨(1589,1592),[40, 44]⟩,
  ⟨(1724,1728),[5]⟩,
  ⟨(1737,1740),[36]⟩,
  ⟨(1741,1748),[16]⟩,
  ⟨(1744,1748),[43]⟩,
  ⟨(1753,1760),[2]⟩,
  ⟨(1757,1764),[11]⟩,
  ⟨(1896,1900),[8, 19]⟩,
  ⟨(1900,1904),[31]⟩,
  ⟨(1916,1920),[56]⟩,
  ⟨(2364,2368),[33, 51]⟩,
  ⟨(2364,2372),[17]⟩,
  ⟨(2373,2380),[9, 22]⟩,
  ⟨(2377,2384),[4, 23, 30]⟩,
  ⟨(2380,2388),[14]⟩,
  ⟨(2381,2388),[41]⟩,
  ⟨(2393,2400),[53]⟩,
  ⟨(2397,2404),[46]⟩,
  ⟨(2536,2540),[39, 48]⟩,
  ⟨(2536,2544),[27]⟩,
  ⟨(2673,2680),[20]⟩,
  ⟨(2675,2680),[38]⟩,
  ⟨(2684,2692),[24]⟩,
  ⟨(2686,2692),[35]⟩,
  ⟨(2688,2696),[21]⟩,
  ⟨(2690,2696),[37]⟩,
  ⟨(2691,2696),[49]⟩,
  ⟨(2691,2700),[26]⟩,
  ⟨(2693,2700),[32, 55]⟩,
  ⟨(2702,2708),[52]⟩,
  ⟨(2702,2712),[12]⟩,
  ⟨(2704,2712),[10, 42, 45]⟩,
  ⟨(2706,2712),[47]⟩,
  ⟨(2706,2716),[28]⟩,
  ⟨(2708,2716),[54]⟩,
  ⟨(2845,2852),[25]⟩,
  ⟨(2847,2852),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R251
