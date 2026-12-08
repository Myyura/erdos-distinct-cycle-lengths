module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R908
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 313), (312, 313), (251, 252), (310, 311), (306, 307), (322, 323), (325, 326), (255, 257), (252, 251), (317, 317), (322, 323), (322, 323), (322, 323), (322, 323), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1431,1436),[0]⟩,
  ⟨(1439,1442),[6]⟩,
  ⟨(1443,1446),[3]⟩,
  ⟨(1450,1456),[15]⟩,
  ⟨(1459,1462),[7]⟩,
  ⟨(1468,1471),[50]⟩,
  ⟨(1548,1552),[18]⟩,
  ⟨(1573,1577),[29]⟩,
  ⟨(1574,1577),[44]⟩,
  ⟨(1577,1581),[40]⟩,
  ⟨(1577,1582),[1]⟩,
  ⟨(1613,1618),[13]⟩,
  ⟨(1734,1740),[2]⟩,
  ⟨(1764,1767),[36]⟩,
  ⟨(1764,1768),[8]⟩,
  ⟨(1767,1772),[19]⟩,
  ⟨(1779,1785),[43]⟩,
  ⟨(1784,1788),[5]⟩,
  ⟨(1869,1874),[16]⟩,
  ⟨(1893,1897),[56]⟩,
  ⟨(1896,1902),[11]⟩,
  ⟨(1902,1907),[31]⟩,
  ⟨(2372,2377),[39]⟩,
  ⟨(2372,2378),[4]⟩,
  ⟨(2379,2384),[22]⟩,
  ⟨(2380,2387),[30]⟩,
  ⟨(2389,2393),[51]⟩,
  ⟨(2392,2397),[33]⟩,
  ⟨(2394,2402),[14]⟩,
  ⟨(2403,2412),[17]⟩,
  ⟨(2407,2414),[23]⟩,
  ⟨(2407,2415),[53]⟩,
  ⟨(2412,2418),[9]⟩,
  ⟨(2437,2443),[48]⟩,
  ⟨(2501,2507),[46]⟩,
  ⟨(2517,2524),[27]⟩,
  ⟨(2542,2549),[41]⟩,
  ⟨(2683,2691),[32]⟩,
  ⟨(2688,2694),[20]⟩,
  ⟨(2691,2698),[10]⟩,
  ⟨(2692,2697),[52]⟩,
  ⟨(2693,2699),[37]⟩,
  ⟨(2697,2703),[34]⟩,
  ⟨(2699,2707),[42]⟩,
  ⟨(2703,2712),[12]⟩,
  ⟨(2704,2710),[24]⟩,
  ⟨(2708,2713),[49]⟩,
  ⟨(2717,2723),[38]⟩,
  ⟨(2720,2727),[47]⟩,
  ⟨(2722,2732),[26]⟩,
  ⟨(2732,2740),[21]⟩,
  ⟨(2732,2741),[45]⟩,
  ⟨(2733,2739),[35]⟩,
  ⟨(2736,2744),[25]⟩,
  ⟨(2748,2757),[55]⟩,
  ⟨(2826,2833),[54]⟩,
  ⟨(2832,2840),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R908
