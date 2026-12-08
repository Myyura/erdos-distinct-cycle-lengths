module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R41
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 252), (251, 252), (251, 252), (311, 312), (307, 308), (323, 324), (326, 328), (320, 324), (314, 312), (317, 316), (323, 324), (323, 324), (323, 324), (323, 324), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1436,1444),[0]⟩,
  ⟨(1446,1448),[3]⟩,
  ⟨(1453,1456),[29]⟩,
  ⟨(1456,1464),[15]⟩,
  ⟨(1458,1464),[1]⟩,
  ⟨(1462,1464),[7]⟩,
  ⟨(1552,1556),[18]⟩,
  ⟨(1568,1572),[6]⟩,
  ⟨(1577,1580),[44]⟩,
  ⟨(1581,1584),[40]⟩,
  ⟨(1597,1600),[50]⟩,
  ⟨(1618,1624),[13]⟩,
  ⟨(1740,1748),[2]⟩,
  ⟨(1750,1756),[16]⟩,
  ⟨(1767,1768),[36]⟩,
  ⟨(1778,1784),[11]⟩,
  ⟨(1785,1792),[43]⟩,
  ⟨(1788,1792),[5]⟩,
  ⟨(1894,1900),[8]⟩,
  ⟨(1897,1900),[56]⟩,
  ⟨(1898,1904),[19]⟩,
  ⟨(1907,1912),[31]⟩,
  ⟨(2380,2388),[4]⟩,
  ⟨(2383,2388),[46]⟩,
  ⟨(2384,2388),[22]⟩,
  ⟨(2387,2396),[30]⟩,
  ⟨(2393,2396),[51]⟩,
  ⟨(2397,2400),[33]⟩,
  ⟨(2402,2412),[14]⟩,
  ⟨(2412,2424),[17]⟩,
  ⟨(2415,2424),[53]⟩,
  ⟨(2416,2424),[23]⟩,
  ⟨(2418,2424),[9]⟩,
  ⟨(2425,2432),[41]⟩,
  ⟨(2503,2508),[39]⟩,
  ⟨(2524,2532),[27]⟩,
  ⟨(2569,2576),[48]⟩,
  ⟨(2691,2700),[32]⟩,
  ⟨(2694,2700),[20]⟩,
  ⟨(2697,2700),[52]⟩,
  ⟨(2700,2708),[10]⟩,
  ⟨(2701,2708),[37]⟩,
  ⟨(2707,2716),[42]⟩,
  ⟨(2709,2716),[54]⟩,
  ⟨(2710,2716),[24]⟩,
  ⟨(2712,2724),[12]⟩,
  ⟨(2713,2716),[49]⟩,
  ⟨(2716,2724),[28]⟩,
  ⟨(2723,2728),[38]⟩,
  ⟨(2729,2736),[47]⟩,
  ⟨(2732,2744),[26]⟩,
  ⟨(2739,2744),[35]⟩,
  ⟨(2741,2752),[45]⟩,
  ⟨(2742,2752),[21]⟩,
  ⟨(2757,2768),[55]⟩,
  ⟨(2829,2836),[34]⟩,
  ⟨(2870,2880),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R41
