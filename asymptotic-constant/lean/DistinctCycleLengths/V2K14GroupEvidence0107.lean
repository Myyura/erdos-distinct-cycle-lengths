module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R107
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 251), (312, 251), (312, 251), (247, 311), (243, 307), (322, 323), (324, 326), (316, 320), (316, 314), (318, 317), (322, 323), (322, 323), (322, 323), (322, 323), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1552),[18]⟩,
  ⟨(1436,1552),[0]⟩,
  ⟨(1444,1446),[3]⟩,
  ⟨(1448,1456),[15]⟩,
  ⟨(1450,1453),[29]⟩,
  ⟨(1452,1458),[1]⟩,
  ⟨(1452,1581),[40]⟩,
  ⟨(1462,1584),[7]⟩,
  ⟨(1564,1568),[6]⟩,
  ⟨(1574,1577),[44]⟩,
  ⟨(1594,1597),[50]⟩,
  ⟨(1612,1618),[13]⟩,
  ⟨(1732,1740),[2]⟩,
  ⟨(1744,1750),[16]⟩,
  ⟨(1766,1767),[36]⟩,
  ⟨(1766,1898),[19]⟩,
  ⟨(1772,1778),[11]⟩,
  ⟨(1776,1907),[31]⟩,
  ⟨(1785,1902),[43]⟩,
  ⟨(1788,1908),[5]⟩,
  ⟨(1888,1894),[8]⟩,
  ⟨(1894,1897),[56]⟩,
  ⟨(2372,2380),[4]⟩,
  ⟨(2372,2503),[39]⟩,
  ⟨(2378,2383),[46]⟩,
  ⟨(2378,2387),[30]⟩,
  ⟨(2380,2384),[22]⟩,
  ⟨(2390,2524),[27]⟩,
  ⟨(2392,2397),[33]⟩,
  ⟨(2393,2514),[51]⟩,
  ⟨(2398,2412),[17]⟩,
  ⟨(2402,2516),[14]⟩,
  ⟨(2406,2415),[53]⟩,
  ⟨(2408,2416),[23]⟩,
  ⟨(2412,2418),[9]⟩,
  ⟨(2418,2425),[41]⟩,
  ⟨(2562,2569),[48]⟩,
  ⟨(2680,2691),[32]⟩,
  ⟨(2686,2694),[20]⟩,
  ⟨(2692,2700),[10]⟩,
  ⟨(2694,2697),[52]⟩,
  ⟨(2694,2701),[37]⟩,
  ⟨(2696,2829),[34]⟩,
  ⟨(2698,2707),[42]⟩,
  ⟨(2700,2712),[12]⟩,
  ⟨(2702,2709),[54]⟩,
  ⟨(2704,2710),[24]⟩,
  ⟨(2708,2716),[28]⟩,
  ⟨(2713,2834),[49]⟩,
  ⟨(2716,2723),[38]⟩,
  ⟨(2718,2732),[26]⟩,
  ⟨(2722,2729),[47]⟩,
  ⟨(2730,2741),[45]⟩,
  ⟨(2732,2742),[21]⟩,
  ⟨(2734,2739),[35]⟩,
  ⟨(2734,2870),[25]⟩,
  ⟨(2757,2870),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R107
