module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R563
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 302), (295, 293), (298, 307), (314, 299), (306, 300), (302, 302), (306, 291), (293, 309), (320, 315), (306, 309), (298, 307), (306, 303), (306, 303), (314, 311), (314, 305)]
def word : Nat → Nat := fun i => (masks0_116[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1488,1523),[3]⟩,
  ⟨(1494,1520),[29]⟩,
  ⟨(1503,1504),[15]⟩,
  ⟨(1508,1526),[24]⟩,
  ⟨(1509,1525),[7]⟩,
  ⟨(1510,1546),[12]⟩,
  ⟨(1516,1534),[35]⟩,
  ⟨(1521,1528),[1]⟩,
  ⟨(1526,1538),[45]⟩,
  ⟨(1529,1540),[0]⟩,
  ⟨(1531,1545),[44]⟩,
  ⟨(1539,1541),[13]⟩,
  ⟨(1794,1829),[8]⟩,
  ⟨(1802,1832),[19]⟩,
  ⟨(1803,1834),[43]⟩,
  ⟨(1812,1814),[5]⟩,
  ⟨(1816,1833),[31]⟩,
  ⟨(1827,1829),[16]⟩,
  ⟨(1829,1833),[36]⟩,
  ⟨(1829,1846),[11]⟩,
  ⟨(1838,1844),[56]⟩,
  ⟨(1839,1861),[2]⟩,
  ⟨(2413,2459),[4]⟩,
  ⟨(2414,2437),[27]⟩,
  ⟨(2416,2424),[51]⟩,
  ⟨(2416,2433),[48]⟩,
  ⟨(2420,2428),[17]⟩,
  ⟨(2420,2468),[39]⟩,
  ⟨(2422,2427),[33]⟩,
  ⟨(2423,2450),[9]⟩,
  ⟨(2427,2438),[23]⟩,
  ⟨(2435,2438),[30]⟩,
  ⟨(2439,2440),[14]⟩,
  ⟨(2443,2447),[41]⟩,
  ⟨(2443,2453),[22]⟩,
  ⟨(2445,2449),[53]⟩,
  ⟨(2455,2466),[46]⟩,
  ⟨(2718,2722),[47]⟩,
  ⟨(2718,2746),[10]⟩,
  ⟨(2720,2755),[52]⟩,
  ⟨(2725,2732),[21]⟩,
  ⟨(2726,2740),[28]⟩,
  ⟨(2728,2733),[37]⟩,
  ⟨(2728,2751),[42]⟩,
  ⟨(2729,2732),[50]⟩,
  ⟨(2729,2745),[26]⟩,
  ⟨(2729,2756),[6]⟩,
  ⟨(2731,2760),[20]⟩,
  ⟨(2733,2767),[34]⟩,
  ⟨(2735,2744),[40]⟩,
  ⟨(2737,2744),[54]⟩,
  ⟨(2737,2759),[25]⟩,
  ⟨(2739,2768),[38]⟩,
  ⟨(2741,2757),[49]⟩,
  ⟨(2741,2769),[32]⟩,
  ⟨(2743,2752),[18]⟩,
  ⟨(2756,2757),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R563
