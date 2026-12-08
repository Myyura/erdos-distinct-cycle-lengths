module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1198
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 246), (234, 245), (292, 293), (316, 293), (316, 317), (311, 312), (328, 329), (316, 317), (316, 317), (325, 305), (292, 317), (316, 317), (345, 336), (309, 300), (321, 312)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1401,1431),[29]⟩,
  ⟨(1432,1437),[1]⟩,
  ⟨(1461,1466),[15]⟩,
  ⟨(1469,1484),[7]⟩,
  ⟨(1491,1496),[0]⟩,
  ⟨(1509,1514),[3]⟩,
  ⟨(1539,1554),[18]⟩,
  ⟨(1565,1573),[50]⟩,
  ⟨(1568,1618),[40]⟩,
  ⟨(1575,1577),[44]⟩,
  ⟨(1582,1607),[6]⟩,
  ⟨(1594,1609),[13]⟩,
  ⟨(1736,1742),[16]⟩,
  ⟨(1767,1773),[11]⟩,
  ⟨(1770,1789),[43]⟩,
  ⟨(1771,1810),[36]⟩,
  ⟨(1785,1799),[2]⟩,
  ⟨(1820,1824),[5]⟩,
  ⟨(1856,1905),[31]⟩,
  ⟨(1887,1908),[56]⟩,
  ⟨(1897,1901),[19]⟩,
  ⟨(1904,1908),[8]⟩,
  ⟨(2346,2364),[23]⟩,
  ⟨(2353,2354),[46]⟩,
  ⟨(2371,2418),[41]⟩,
  ⟨(2403,2411),[17]⟩,
  ⟨(2407,2454),[30]⟩,
  ⟨(2414,2436),[22]⟩,
  ⟨(2418,2455),[33]⟩,
  ⟨(2419,2421),[4]⟩,
  ⟨(2424,2435),[51]⟩,
  ⟨(2431,2433),[9]⟩,
  ⟨(2432,2444),[14]⟩,
  ⟨(2447,2448),[53]⟩,
  ⟨(2478,2535),[39]⟩,
  ⟨(2533,2542),[48]⟩,
  ⟨(2533,2545),[27]⟩,
  ⟨(2678,2689),[28]⟩,
  ⟨(2681,2717),[37]⟩,
  ⟨(2683,2684),[10]⟩,
  ⟨(2694,2740),[32]⟩,
  ⟨(2700,2701),[21]⟩,
  ⟨(2700,2712),[47]⟩,
  ⟨(2716,2752),[38]⟩,
  ⟨(2719,2785),[42]⟩,
  ⟨(2722,2724),[54]⟩,
  ⟨(2724,2732),[52]⟩,
  ⟨(2731,2787),[35]⟩,
  ⟨(2734,2736),[45]⟩,
  ⟨(2736,2737),[24]⟩,
  ⟨(2737,2745),[49]⟩,
  ⟨(2738,2747),[26]⟩,
  ⟨(2757,2759),[55]⟩,
  ⟨(2759,2760),[20]⟩,
  ⟨(2779,2790),[12]⟩,
  ⟨(2819,2820),[25]⟩,
  ⟨(2838,2894),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1198
