module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1606
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 250), (303, 306), (303, 305), (242, 221), (253, 257), (315, 317), (311, 313), (314, 318), (315, 315), (316, 318), (311, 316), (316, 319), (319, 321), (310, 314), (311, 312)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1410,1418),[15]⟩,
  ⟨(1412,1424),[29]⟩,
  ⟨(1420,1427),[18]⟩,
  ⟨(1425,1440),[1]⟩,
  ⟨(1436,1446),[40]⟩,
  ⟨(1438,1448),[3]⟩,
  ⟨(1542,1554),[0]⟩,
  ⟨(1552,1562),[7]⟩,
  ⟨(1564,1576),[44]⟩,
  ⟨(1569,1580),[6]⟩,
  ⟨(1571,1584),[13]⟩,
  ⟨(1572,1586),[50]⟩,
  ⟨(1718,1726),[16]⟩,
  ⟨(1728,1740),[36]⟩,
  ⟨(1739,1756),[2]⟩,
  ⟨(1740,1747),[31]⟩,
  ⟨(1748,1754),[19]⟩,
  ⟨(1754,1770),[11]⟩,
  ⟨(1861,1874),[5]⟩,
  ⟨(1862,1880),[43]⟩,
  ⟨(1882,1894),[8]⟩,
  ⟨(1883,1900),[56]⟩,
  ⟨(2347,2350),[17]⟩,
  ⟨(2354,2359),[22]⟩,
  ⟨(2354,2360),[30]⟩,
  ⟨(2360,2366),[33]⟩,
  ⟨(2362,2364),[23]⟩,
  ⟨(2362,2365),[41]⟩,
  ⟨(2367,2390),[46]⟩,
  ⟨(2371,2390),[9]⟩,
  ⟨(2374,2377),[39]⟩,
  ⟨(2374,2392),[4]⟩,
  ⟨(2376,2378),[27]⟩,
  ⟨(2380,2404),[53]⟩,
  ⟨(2486,2504),[51]⟩,
  ⟨(2491,2512),[14]⟩,
  ⟨(2511,2532),[48]⟩,
  ⟨(2666,2668),[20]⟩,
  ⟨(2667,2668),[32]⟩,
  ⟨(2668,2669),[38]⟩,
  ⟨(2668,2672),[24]⟩,
  ⟨(2672,2676),[37]⟩,
  ⟨(2673,2674),[21]⟩,
  ⟨(2674,2679),[35]⟩,
  ⟨(2675,2676),[28]⟩,
  ⟨(2676,2680),[26]⟩,
  ⟨(2678,2679),[42]⟩,
  ⟨(2681,2708),[45]⟩,
  ⟨(2683,2706),[52]⟩,
  ⟨(2685,2708),[10]⟩,
  ⟨(2687,2690),[25]⟩,
  ⟨(2688,2712),[54]⟩,
  ⟨(2690,2712),[12]⟩,
  ⟨(2692,2696),[34]⟩,
  ⟨(2694,2718),[47]⟩,
  ⟨(2803,2824),[49]⟩,
  ⟨(2803,2830),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1606
