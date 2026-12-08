module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1303
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 246), (244, 245), (292, 293), (316, 293), (316, 317), (311, 312), (328, 329), (316, 317), (316, 317), (340, 317), (292, 317), (316, 317), (340, 341), (297, 288), (321, 312)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1413,1456),[29]⟩,
  ⟨(1425,1430),[1]⟩,
  ⟨(1461,1466),[15]⟩,
  ⟨(1479,1484),[7]⟩,
  ⟨(1496,1501),[0]⟩,
  ⟨(1509,1514),[3]⟩,
  ⟨(1527,1542),[18]⟩,
  ⟨(1575,1590),[6]⟩,
  ⟨(1580,1585),[50]⟩,
  ⟨(1585,1628),[40]⟩,
  ⟨(1587,1592),[13, 44]⟩,
  ⟨(1742,1746),[16]⟩,
  ⟨(1772,1778),[11]⟩,
  ⟨(1773,1787),[2]⟩,
  ⟨(1783,1825),[36]⟩,
  ⟨(1795,1801),[43]⟩,
  ⟨(1813,1817),[5]⟩,
  ⟨(1856,1908),[31]⟩,
  ⟨(1892,1906),[56]⟩,
  ⟨(1896,1902),[19]⟩,
  ⟨(1904,1908),[8]⟩,
  ⟨(2354,2366),[46]⟩,
  ⟨(2356,2364),[23]⟩,
  ⟨(2376,2426),[41]⟩,
  ⟨(2399,2401),[17]⟩,
  ⟨(2407,2419),[22]⟩,
  ⟨(2419,2421),[9]⟩,
  ⟨(2419,2469),[30]⟩,
  ⟨(2424,2426),[4]⟩,
  ⟨(2425,2437),[14]⟩,
  ⟨(2435,2475),[33]⟩,
  ⟨(2447,2449),[51]⟩,
  ⟨(2457,2465),[53]⟩,
  ⟨(2478,2538),[39]⟩,
  ⟨(2538,2540),[27, 48]⟩,
  ⟨(2671,2682),[10, 28]⟩,
  ⟨(2693,2694),[21]⟩,
  ⟨(2693,2742),[37]⟩,
  ⟨(2694,2753),[32]⟩,
  ⟨(2716,2765),[38]⟩,
  ⟨(2720,2729),[47]⟩,
  ⟨(2724,2735),[52]⟩,
  ⟨(2724,2783),[42]⟩,
  ⟨(2736,2737),[24, 45]⟩,
  ⟨(2736,2785),[35]⟩,
  ⟨(2741,2742),[54]⟩,
  ⟨(2742,2753),[49]⟩,
  ⟨(2743,2752),[26]⟩,
  ⟨(2764,2765),[20, 55]⟩,
  ⟨(2784,2785),[12]⟩,
  ⟨(2807,2808),[25]⟩,
  ⟨(2855,2904),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1303
