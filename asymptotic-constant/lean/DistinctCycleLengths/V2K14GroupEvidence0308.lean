module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R308
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 250), (250, 250), (295, 250), (309, 310), (305, 306), (274, 322), (275, 324), (313, 316), (317, 316), (318, 318), (321, 322), (321, 322), (321, 322), (321, 322), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1421,1428),[0]⟩,
  ⟨(1444,1533),[3]⟩,
  ⟨(1446,1450),[29]⟩,
  ⟨(1446,1452),[1]⟩,
  ⟨(1448,1533),[15]⟩,
  ⟨(1457,1460),[7]⟩,
  ⟨(1476,1574),[44]⟩,
  ⟨(1512,1612),[13]⟩,
  ⟨(1544,1548),[18]⟩,
  ⟨(1560,1564),[6]⟩,
  ⟨(1574,1578),[40]⟩,
  ⟨(1590,1594),[50]⟩,
  ⟨(1732,1817),[2]⟩,
  ⟨(1738,1744),[16]⟩,
  ⟨(1766,1772),[11]⟩,
  ⟨(1766,1855),[36]⟩,
  ⟨(1771,1778),[43]⟩,
  ⟨(1779,1784),[5]⟩,
  ⟨(1788,1888),[8]⟩,
  ⟨(1802,1902),[31]⟩,
  ⟨(1886,1892),[19]⟩,
  ⟨(1890,1894),[56]⟩,
  ⟨(2364,2372),[4]⟩,
  ⟨(2367,2378),[30]⟩,
  ⟨(2372,2378),[46]⟩,
  ⟨(2380,2467),[22]⟩,
  ⟨(2383,2392),[14]⟩,
  ⟨(2385,2390),[51]⟩,
  ⟨(2389,2394),[33]⟩,
  ⟨(2389,2400),[17]⟩,
  ⟨(2400,2408),[23]⟩,
  ⟨(2403,2412),[9]⟩,
  ⟨(2406,2489),[53]⟩,
  ⟨(2410,2418),[41]⟩,
  ⟨(2414,2516),[27]⟩,
  ⟨(2460,2562),[48]⟩,
  ⟨(2492,2498),[39]⟩,
  ⟨(2673,2682),[32]⟩,
  ⟨(2681,2688),[20]⟩,
  ⟨(2684,2692),[10]⟩,
  ⟨(2686,2694),[37]⟩,
  ⟨(2687,2700),[12]⟩,
  ⟨(2694,2702),[54]⟩,
  ⟨(2694,2781),[52]⟩,
  ⟨(2695,2704),[24]⟩,
  ⟨(2698,2781),[42]⟩,
  ⟨(2700,2708),[28]⟩,
  ⟨(2705,2710),[49]⟩,
  ⟨(2709,2720),[26]⟩,
  ⟨(2711,2718),[38]⟩,
  ⟨(2714,2722),[47]⟩,
  ⟨(2717,2730),[45]⟩,
  ⟨(2720,2822),[34]⟩,
  ⟨(2722,2732),[21]⟩,
  ⟨(2725,2734),[35]⟩,
  ⟨(2735,2746),[55]⟩,
  ⟨(2756,2860),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R308
