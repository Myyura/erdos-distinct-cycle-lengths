module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R106
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 311), (248, 311), (248, 250), (308, 309), (304, 305), (320, 321), (320, 322), (308, 249), (320, 255), (320, 319), (320, 321), (320, 321), (320, 321), (320, 321), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1412,1420),[0]⟩,
  ⟨(1432,1440),[15]⟩,
  ⟨(1434,1556),[6]⟩,
  ⟨(1440,1442),[3]⟩,
  ⟨(1440,1570),[1]⟩,
  ⟨(1444,1571),[29]⟩,
  ⟨(1456,1458),[7]⟩,
  ⟨(1465,1588),[50]⟩,
  ⟨(1540,1544),[18]⟩,
  ⟨(1568,1571),[44]⟩,
  ⟨(1572,1575),[40]⟩,
  ⟨(1600,1606),[13]⟩,
  ⟨(1716,1724),[2]⟩,
  ⟨(1732,1862),[16]⟩,
  ⟨(1756,1876),[8]⟩,
  ⟨(1760,1880),[19]⟩,
  ⟨(1760,1890),[11]⟩,
  ⟨(1764,1765),[36]⟩,
  ⟨(1764,1771),[43]⟩,
  ⟨(1776,1780),[5]⟩,
  ⟨(1888,1891),[56]⟩,
  ⟨(1892,1897),[31]⟩,
  ⟨(2356,2362),[4]⟩,
  ⟨(2360,2369),[30]⟩,
  ⟨(2367,2488),[39]⟩,
  ⟨(2368,2497),[46]⟩,
  ⟨(2372,2376),[22]⟩,
  ⟨(2372,2382),[14]⟩,
  ⟨(2376,2388),[17]⟩,
  ⟨(2384,2387),[51]⟩,
  ⟨(2388,2391),[33]⟩,
  ⟨(2388,2397),[53]⟩,
  ⟨(2392,2398),[23]⟩,
  ⟨(2400,2406),[9]⟩,
  ⟨(2404,2535),[41]⟩,
  ⟨(2429,2548),[48]⟩,
  ⟨(2500,2508),[27]⟩,
  ⟨(2664,2673),[32]⟩,
  ⟨(2676,2682),[10, 20]⟩,
  ⟨(2676,2688),[12]⟩,
  ⟨(2680,2685),[37]⟩,
  ⟨(2680,2689),[42]⟩,
  ⟨(2688,2691),[52]⟩,
  ⟨(2688,2819),[54]⟩,
  ⟨(2689,2808),[34]⟩,
  ⟨(2692,2698),[24]⟩,
  ⟨(2692,2824),[28]⟩,
  ⟨(2696,2708),[26]⟩,
  ⟨(2704,2707),[49]⟩,
  ⟨(2708,2713),[38, 47]⟩,
  ⟨(2708,2719),[45]⟩,
  ⟨(2712,2720),[21]⟩,
  ⟨(2724,2729),[35]⟩,
  ⟨(2724,2735),[55]⟩,
  ⟨(2724,2840),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R106
