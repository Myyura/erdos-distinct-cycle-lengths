module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1360
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 249), (279, 249), (279, 249), (277, 309), (273, 305), (320, 321), (321, 322), (310, 312), (319, 318), (319, 319), (320, 321), (320, 321), (320, 321), (320, 321), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1420,1477),[0]⟩,
  ⟨(1434,1440),[15]⟩,
  ⟨(1439,1442),[3]⟩,
  ⟨(1441,1446),[1]⟩,
  ⟨(1443,1447),[29]⟩,
  ⟨(1458,1517),[7]⟩,
  ⟨(1478,1544),[18]⟩,
  ⟨(1509,1575),[40]⟩,
  ⟨(1557,1560),[6]⟩,
  ⟨(1568,1571),[44]⟩,
  ⟨(1588,1591),[50]⟩,
  ⟨(1601,1606),[13]⟩,
  ⟨(1718,1724),[2]⟩,
  ⟨(1733,1738),[16]⟩,
  ⟨(1760,1766),[11]⟩,
  ⟨(1762,1765),[36]⟩,
  ⟨(1771,1827),[43]⟩,
  ⟨(1780,1838),[5]⟩,
  ⟨(1819,1886),[19]⟩,
  ⟨(1830,1897),[31]⟩,
  ⟨(1878,1882),[8]⟩,
  ⟨(1887,1891),[56]⟩,
  ⟨(2358,2364),[4]⟩,
  ⟨(2362,2369),[30]⟩,
  ⟨(2367,2373),[46]⟩,
  ⟨(2371,2376),[22]⟩,
  ⟨(2379,2388),[17]⟩,
  ⟨(2382,2436),[14]⟩,
  ⟨(2386,2391),[33]⟩,
  ⟨(2387,2445),[51]⟩,
  ⟨(2389,2397),[53]⟩,
  ⟨(2393,2400),[23]⟩,
  ⟨(2400,2406),[9]⟩,
  ⟨(2404,2411),[41]⟩,
  ⟨(2426,2493),[39]⟩,
  ⟨(2439,2508),[27]⟩,
  ⟨(2549,2555),[48]⟩,
  ⟨(2665,2673),[32]⟩,
  ⟨(2676,2682),[20]⟩,
  ⟨(2677,2684),[10]⟩,
  ⟨(2679,2688),[12]⟩,
  ⟨(2681,2687),[37]⟩,
  ⟨(2681,2689),[42]⟩,
  ⟨(2686,2691),[52]⟩,
  ⟨(2688,2695),[54]⟩,
  ⟨(2692,2698),[24]⟩,
  ⟨(2692,2700),[28]⟩,
  ⟨(2698,2708),[26]⟩,
  ⟨(2707,2713),[38]⟩,
  ⟨(2707,2764),[49]⟩,
  ⟨(2708,2715),[47]⟩,
  ⟨(2710,2719),[45]⟩,
  ⟨(2714,2722),[21]⟩,
  ⟨(2723,2729),[35]⟩,
  ⟨(2735,2788),[55]⟩,
  ⟨(2747,2815),[34]⟩,
  ⟨(2780,2850),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1360
