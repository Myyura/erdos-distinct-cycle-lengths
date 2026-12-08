module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1495
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(259, 269), (254, 254), (248, 264), (328, 329), (323, 323), (306, 290), (312, 298), (305, 305), (313, 310), (323, 318), (325, 324), (313, 311), (310, 308), (326, 322), (322, 321)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1429,1434),[7]⟩,
  ⟨(1441,1442),[0]⟩,
  ⟨(1453,1474),[3]⟩,
  ⟨(1460,1470),[29]⟩,
  ⟨(1465,1491),[15]⟩,
  ⟨(1466,1474),[1]⟩,
  ⟨(1529,1567),[13]⟩,
  ⟨(1551,1588),[44]⟩,
  ⟨(1566,1576),[6]⟩,
  ⟨(1568,1579),[50]⟩,
  ⟨(1589,1597),[40]⟩,
  ⟨(1619,1624),[18]⟩,
  ⟨(1755,1761),[43]⟩,
  ⟨(1755,1765),[11]⟩,
  ⟨(1756,1763),[5]⟩,
  ⟨(1783,1804),[2]⟩,
  ⟨(1784,1801),[36]⟩,
  ⟨(1795,1800),[16]⟩,
  ⟨(1835,1871),[8]⟩,
  ⟨(1880,1918),[31]⟩,
  ⟨(1899,1904),[19]⟩,
  ⟨(1904,1919),[56]⟩,
  ⟨(2375,2384),[14]⟩,
  ⟨(2387,2400),[9]⟩,
  ⟨(2388,2398),[4]⟩,
  ⟨(2392,2403),[23]⟩,
  ⟨(2394,2403),[30]⟩,
  ⟨(2396,2405),[33]⟩,
  ⟨(2400,2410),[51]⟩,
  ⟨(2406,2422),[53]⟩,
  ⟨(2409,2425),[41]⟩,
  ⟨(2419,2421),[17]⟩,
  ⟨(2421,2438),[46]⟩,
  ⟨(2431,2447),[22]⟩,
  ⟨(2475,2520),[48]⟩,
  ⟨(2504,2539),[27]⟩,
  ⟨(2539,2553),[39]⟩,
  ⟨(2689,2698),[12]⟩,
  ⟨(2701,2718),[47]⟩,
  ⟨(2704,2716),[55]⟩,
  ⟨(2705,2721),[10]⟩,
  ⟨(2708,2712),[26]⟩,
  ⟨(2708,2725),[35]⟩,
  ⟨(2711,2727),[49]⟩,
  ⟨(2713,2727),[45]⟩,
  ⟨(2715,2729),[37]⟩,
  ⟨(2716,2726),[24]⟩,
  ⟨(2719,2732),[21]⟩,
  ⟨(2726,2735),[32]⟩,
  ⟨(2726,2741),[54]⟩,
  ⟨(2728,2743),[28]⟩,
  ⟨(2729,2740),[38]⟩,
  ⟨(2731,2735),[20]⟩,
  ⟨(2734,2747),[42]⟩,
  ⟨(2752,2762),[52]⟩,
  ⟨(2802,2842),[34]⟩,
  ⟨(2812,2851),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1495
