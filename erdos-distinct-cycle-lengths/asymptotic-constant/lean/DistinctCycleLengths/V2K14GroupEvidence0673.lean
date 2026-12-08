module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R673
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(259, 252), (252, 252), (259, 252), (311, 312), (307, 308), (316, 324), (319, 328), (323, 324), (312, 312), (316, 316), (323, 324), (323, 324), (323, 324), (323, 324), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1441,1444),[0]⟩,
  ⟨(1448,1460),[3]⟩,
  ⟨(1454,1456),[29]⟩,
  ⟨(1460,1464),[1]⟩,
  ⟨(1462,1464),[7]⟩,
  ⟨(1464,1475),[15]⟩,
  ⟨(1552,1556),[18]⟩,
  ⟨(1562,1580),[44]⟩,
  ⟨(1569,1572),[6]⟩,
  ⟨(1580,1584),[40]⟩,
  ⟨(1597,1600),[50]⟩,
  ⟨(1604,1624),[13]⟩,
  ⟨(1748,1759),[2]⟩,
  ⟨(1752,1756),[16]⟩,
  ⟨(1768,1780),[36]⟩,
  ⟨(1780,1784),[11]⟩,
  ⟨(1788,1792),[5]⟩,
  ⟨(1789,1792),[43]⟩,
  ⟨(1881,1900),[8]⟩,
  ⟨(1892,1912),[31]⟩,
  ⟨(1896,1900),[56]⟩,
  ⟨(1899,1904),[19]⟩,
  ⟨(2383,2388),[4]⟩,
  ⟨(2384,2388),[46]⟩,
  ⟨(2388,2398),[22]⟩,
  ⟨(2391,2396),[30]⟩,
  ⟨(2392,2396),[51]⟩,
  ⟨(2396,2400),[33]⟩,
  ⟨(2407,2412),[14]⟩,
  ⟨(2417,2424),[17]⟩,
  ⟨(2418,2424),[9]⟩,
  ⟨(2419,2424),[23]⟩,
  ⟨(2424,2433),[53]⟩,
  ⟨(2426,2432),[41]⟩,
  ⟨(2503,2508),[39]⟩,
  ⟨(2510,2532),[27]⟩,
  ⟨(2555,2576),[48]⟩,
  ⟨(2694,2700),[20]⟩,
  ⟨(2695,2700),[32]⟩,
  ⟨(2700,2710),[52]⟩,
  ⟨(2703,2708),[10, 37]⟩,
  ⟨(2710,2716),[24, 54]⟩,
  ⟨(2712,2716),[49]⟩,
  ⟨(2716,2725),[42]⟩,
  ⟨(2717,2724),[12]⟩,
  ⟨(2718,2724),[28]⟩,
  ⟨(2722,2728),[38]⟩,
  ⟨(2731,2736),[47]⟩,
  ⟨(2737,2744),[26]⟩,
  ⟨(2738,2744),[35]⟩,
  ⟨(2745,2752),[21, 45]⟩,
  ⟨(2761,2768),[55]⟩,
  ⟨(2815,2836),[34]⟩,
  ⟨(2857,2880),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R673
