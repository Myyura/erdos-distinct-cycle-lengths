module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1035
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(239, 255), (289, 290), (287, 302), (320, 304), (264, 233), (312, 318), (311, 352), (311, 292), (323, 328), (312, 315), (311, 316), (299, 304), (311, 316), (311, 316), (311, 316)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1414,1446),[1]⟩,
  ⟨(1424,1434),[3]⟩,
  ⟨(1468,1469),[15]⟩,
  ⟨(1472,1482),[29]⟩,
  ⟨(1472,1506),[40]⟩,
  ⟨(1485,1517),[18]⟩,
  ⟨(1509,1552),[0]⟩,
  ⟨(1510,1542),[7]⟩,
  ⟨(1544,1606),[13]⟩,
  ⟨(1555,1556),[50]⟩,
  ⟨(1557,1617),[44]⟩,
  ⟨(1567,1568),[6]⟩,
  ⟨(1714,1716),[11]⟩,
  ⟨(1714,1723),[2]⟩,
  ⟨(1780,1808),[36]⟩,
  ⟨(1781,1833),[16]⟩,
  ⟨(1789,1840),[19]⟩,
  ⟨(1822,1833),[43]⟩,
  ⟨(1830,1838),[31]⟩,
  ⟨(1832,1904),[5]⟩,
  ⟨(1855,1883),[56]⟩,
  ⟨(1867,1910),[8]⟩,
  ⟨(2333,2334),[53]⟩,
  ⟨(2346,2408),[9]⟩,
  ⟨(2349,2359),[46]⟩,
  ⟨(2359,2382),[4]⟩,
  ⟨(2392,2452),[41]⟩,
  ⟨(2403,2454),[30]⟩,
  ⟨(2404,2405),[17]⟩,
  ⟨(2404,2407),[23]⟩,
  ⟨(2406,2418),[33]⟩,
  ⟨(2408,2451),[39]⟩,
  ⟨(2413,2453),[22]⟩,
  ⟨(2431,2454),[14]⟩,
  ⟨(2439,2459),[27]⟩,
  ⟨(2443,2523),[51]⟩,
  ⟨(2502,2553),[48]⟩,
  ⟨(2645,2688),[12]⟩,
  ⟨(2647,2697),[54]⟩,
  ⟨(2652,2659),[10]⟩,
  ⟨(2657,2685),[52]⟩,
  ⟨(2658,2699),[45]⟩,
  ⟨(2663,2672),[47]⟩,
  ⟨(2675,2704),[26]⟩,
  ⟨(2686,2717),[32]⟩,
  ⟨(2701,2720),[42]⟩,
  ⟨(2703,2735),[28]⟩,
  ⟨(2713,2795),[24]⟩,
  ⟨(2715,2756),[37]⟩,
  ⟨(2716,2744),[38]⟩,
  ⟨(2726,2769),[21]⟩,
  ⟨(2726,2806),[35]⟩,
  ⟨(2727,2757),[20]⟩,
  ⟨(2742,2803),[55]⟩,
  ⟨(2762,2763),[25]⟩,
  ⟨(2767,2817),[49]⟩,
  ⟨(2774,2775),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1035
