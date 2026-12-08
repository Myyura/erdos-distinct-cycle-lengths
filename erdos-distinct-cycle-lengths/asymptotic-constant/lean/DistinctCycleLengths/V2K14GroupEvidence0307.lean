module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R307
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(265, 250), (250, 250), (265, 250), (309, 310), (305, 306), (306, 322), (307, 324), (315, 316), (316, 316), (318, 318), (321, 322), (321, 322), (321, 322), (321, 322), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1425,1428),[0]⟩,
  ⟨(1444,1472),[3]⟩,
  ⟨(1448,1450),[29]⟩,
  ⟨(1448,1452),[1]⟩,
  ⟨(1448,1475),[15]⟩,
  ⟨(1458,1460),[7]⟩,
  ⟨(1540,1574),[44]⟩,
  ⟨(1544,1548),[18]⟩,
  ⟨(1561,1564),[6]⟩,
  ⟨(1574,1578),[40]⟩,
  ⟨(1576,1612),[13]⟩,
  ⟨(1591,1594),[50]⟩,
  ⟨(1732,1759),[2]⟩,
  ⟨(1740,1744),[16]⟩,
  ⟨(1766,1794),[36]⟩,
  ⟨(1768,1772),[11]⟩,
  ⟨(1775,1778),[43]⟩,
  ⟨(1780,1784),[5]⟩,
  ⟨(1853,1888),[8]⟩,
  ⟨(1866,1902),[31]⟩,
  ⟨(1887,1892),[19]⟩,
  ⟨(1890,1894),[56]⟩,
  ⟨(2367,2372),[4]⟩,
  ⟨(2373,2378),[30]⟩,
  ⟨(2374,2378),[46]⟩,
  ⟨(2380,2406),[22]⟩,
  ⟨(2386,2390),[51]⟩,
  ⟨(2387,2392),[14]⟩,
  ⟨(2390,2394),[33]⟩,
  ⟨(2393,2400),[17]⟩,
  ⟨(2403,2408),[23]⟩,
  ⟨(2406,2412),[9]⟩,
  ⟨(2406,2431),[53]⟩,
  ⟨(2412,2418),[41]⟩,
  ⟨(2478,2516),[27]⟩,
  ⟨(2493,2498),[39]⟩,
  ⟨(2525,2562),[48]⟩,
  ⟨(2677,2682),[32]⟩,
  ⟨(2682,2688),[20]⟩,
  ⟨(2687,2692),[10]⟩,
  ⟨(2689,2694),[37]⟩,
  ⟨(2693,2700),[12]⟩,
  ⟨(2694,2720),[52]⟩,
  ⟨(2696,2702),[54]⟩,
  ⟨(2698,2704),[24]⟩,
  ⟨(2698,2723),[42]⟩,
  ⟨(2702,2708),[28]⟩,
  ⟨(2706,2710),[49]⟩,
  ⟨(2712,2718),[38]⟩,
  ⟨(2713,2720),[26]⟩,
  ⟨(2717,2722),[47]⟩,
  ⟨(2723,2730),[45]⟩,
  ⟨(2725,2732),[21]⟩,
  ⟨(2728,2734),[35]⟩,
  ⟨(2739,2746),[55]⟩,
  ⟨(2785,2822),[34]⟩,
  ⟨(2821,2860),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R307
