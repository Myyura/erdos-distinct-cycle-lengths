module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R40
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(250, 251), (250, 251), (250, 251), (310, 311), (306, 307), (322, 323), (324, 326), (316, 320), (316, 314), (318, 317), (322, 323), (322, 323), (322, 323), (322, 323), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1428,1436),[0]⟩,
  ⟨(1444,1446),[3]⟩,
  ⟨(1448,1456),[15]⟩,
  ⟨(1450,1453),[29]⟩,
  ⟨(1452,1458),[1]⟩,
  ⟨(1460,1462),[7]⟩,
  ⟨(1548,1552),[18]⟩,
  ⟨(1564,1568),[6]⟩,
  ⟨(1574,1577),[44]⟩,
  ⟨(1578,1581),[40]⟩,
  ⟨(1594,1597),[50]⟩,
  ⟨(1612,1618),[13]⟩,
  ⟨(1732,1740),[2]⟩,
  ⟨(1744,1750),[16]⟩,
  ⟨(1766,1767),[36]⟩,
  ⟨(1772,1778),[11]⟩,
  ⟨(1778,1785),[43]⟩,
  ⟨(1784,1788),[5]⟩,
  ⟨(1888,1894),[8]⟩,
  ⟨(1892,1898),[19]⟩,
  ⟨(1894,1897),[56]⟩,
  ⟨(1902,1907),[31]⟩,
  ⟨(2372,2380),[4]⟩,
  ⟨(2378,2383),[46]⟩,
  ⟨(2378,2387),[30]⟩,
  ⟨(2380,2384),[22]⟩,
  ⟨(2390,2393),[51]⟩,
  ⟨(2392,2402),[14]⟩,
  ⟨(2394,2397),[33]⟩,
  ⟨(2400,2412),[17]⟩,
  ⟨(2406,2415),[53]⟩,
  ⟨(2408,2416),[23]⟩,
  ⟨(2412,2418),[9]⟩,
  ⟨(2418,2425),[41]⟩,
  ⟨(2498,2503),[39]⟩,
  ⟨(2516,2524),[27]⟩,
  ⟨(2562,2569),[48]⟩,
  ⟨(2682,2691),[32]⟩,
  ⟨(2688,2694),[20]⟩,
  ⟨(2692,2700),[10]⟩,
  ⟨(2694,2697),[52]⟩,
  ⟨(2694,2701),[37]⟩,
  ⟨(2698,2707),[42]⟩,
  ⟨(2700,2712),[12]⟩,
  ⟨(2702,2709),[54]⟩,
  ⟨(2704,2710),[24]⟩,
  ⟨(2708,2716),[28]⟩,
  ⟨(2710,2713),[49]⟩,
  ⟨(2718,2723),[38]⟩,
  ⟨(2720,2732),[26]⟩,
  ⟨(2722,2729),[47]⟩,
  ⟨(2730,2741),[45]⟩,
  ⟨(2732,2742),[21]⟩,
  ⟨(2734,2739),[35]⟩,
  ⟨(2746,2757),[55]⟩,
  ⟨(2822,2829),[34]⟩,
  ⟨(2860,2870),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R40
