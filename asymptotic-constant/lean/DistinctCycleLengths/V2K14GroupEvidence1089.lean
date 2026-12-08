module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1089
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(249, 286), (249, 242), (249, 286), (321, 311), (297, 335), (321, 313), (321, 265), (312, 305), (306, 330), (319, 308), (357, 299), (321, 335), (297, 335), (321, 287), (320, 310)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1398,1572),[3]⟩,
  ⟨(1408,1451),[0]⟩,
  ⟨(1415,1437),[1]⟩,
  ⟨(1446,1506),[7]⟩,
  ⟨(1459,1460),[29]⟩,
  ⟨(1487,1488),[15]⟩,
  ⟨(1495,1638),[44]⟩,
  ⟨(1535,1581),[13]⟩,
  ⟨(1542,1616),[18]⟩,
  ⟨(1555,1624),[40]⟩,
  ⟨(1556,1567),[6]⟩,
  ⟨(1577,1615),[50]⟩,
  ⟨(1713,1817),[16]⟩,
  ⟨(1734,1846),[11]⟩,
  ⟨(1743,1745),[5]⟩,
  ⟨(1748,1809),[2]⟩,
  ⟨(1753,1807),[43]⟩,
  ⟨(1765,1856),[36]⟩,
  ⟨(1819,1900),[31]⟩,
  ⟨(1858,1901),[8]⟩,
  ⟨(1874,1935),[56]⟩,
  ⟨(1890,1915),[19]⟩,
  ⟨(2330,2427),[17]⟩,
  ⟨(2351,2408),[4]⟩,
  ⟨(2359,2460),[33]⟩,
  ⟨(2369,2398),[41]⟩,
  ⟨(2375,2442),[51]⟩,
  ⟨(2380,2433),[46]⟩,
  ⟨(2384,2412),[30]⟩,
  ⟨(2385,2437),[9]⟩,
  ⟨(2390,2413),[14]⟩,
  ⟨(2401,2489),[53]⟩,
  ⟨(2420,2444),[22]⟩,
  ⟨(2421,2436),[23]⟩,
  ⟨(2442,2554),[48]⟩,
  ⟨(2503,2555),[27]⟩,
  ⟨(2517,2521),[39]⟩,
  ⟨(2660,2733),[21]⟩,
  ⟨(2662,2746),[55]⟩,
  ⟨(2684,2746),[45]⟩,
  ⟨(2687,2770),[12]⟩,
  ⟨(2692,2718),[37]⟩,
  ⟨(2696,2743),[10]⟩,
  ⟨(2697,2709),[32]⟩,
  ⟨(2699,2704),[38]⟩,
  ⟨(2704,2721),[35]⟩,
  ⟨(2707,2753),[47]⟩,
  ⟨(2709,2763),[42]⟩,
  ⟨(2710,2739),[49]⟩,
  ⟨(2713,2717),[20]⟩,
  ⟨(2715,2730),[54]⟩,
  ⟨(2718,2756),[28]⟩,
  ⟨(2724,2761),[26]⟩,
  ⟨(2735,2765),[24]⟩,
  ⟨(2739,2776),[52]⟩,
  ⟨(2780,2877),[25]⟩,
  ⟨(2812,2814),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1089
