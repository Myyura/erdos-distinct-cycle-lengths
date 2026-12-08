module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1373
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(259, 279), (259, 279), (248, 252), (308, 313), (304, 309), (320, 325), (320, 325), (296, 286), (307, 296), (319, 324), (320, 325), (320, 325), (320, 325), (320, 325), (288, 292)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1411,1434),[0]⟩,
  ⟨(1431,1455),[15]⟩,
  ⟨(1438,1461),[3]⟩,
  ⟨(1454,1477),[7]⟩,
  ⟨(1462,1517),[1]⟩,
  ⟨(1465,1520),[29]⟩,
  ⟨(1524,1531),[6]⟩,
  ⟨(1540,1564),[18]⟩,
  ⟨(1556,1562),[50]⟩,
  ⟨(1567,1591),[44]⟩,
  ⟨(1571,1596),[40]⟩,
  ⟨(1600,1625),[13]⟩,
  ⟨(1715,1743),[2]⟩,
  ⟨(1754,1813),[16]⟩,
  ⟨(1761,1789),[36]⟩,
  ⟨(1762,1791),[43]⟩,
  ⟨(1774,1802),[5]⟩,
  ⟨(1782,1842),[11]⟩,
  ⟨(1849,1851),[8]⟩,
  ⟨(1854,1855),[19]⟩,
  ⟨(1887,1916),[56]⟩,
  ⟨(1891,1921),[31]⟩,
  ⟨(2353,2391),[4]⟩,
  ⟨(2358,2396),[30]⟩,
  ⟨(2370,2407),[22]⟩,
  ⟨(2371,2409),[14]⟩,
  ⟨(2375,2414),[17]⟩,
  ⟨(2381,2418),[51]⟩,
  ⟨(2385,2423),[33]⟩,
  ⟨(2386,2425),[53]⟩,
  ⟨(2389,2428),[23]⟩,
  ⟨(2389,2458),[46]⟩,
  ⟨(2398,2436),[9]⟩,
  ⟨(2425,2495),[41]⟩,
  ⟨(2462,2470),[39]⟩,
  ⟨(2500,2539),[27]⟩,
  ⟨(2522,2531),[48]⟩,
  ⟨(2662,2705),[32]⟩,
  ⟨(2673,2716),[10]⟩,
  ⟨(2674,2716),[20]⟩,
  ⟨(2675,2718),[12]⟩,
  ⟨(2676,2719),[37]⟩,
  ⟨(2678,2721),[42]⟩,
  ⟨(2685,2727),[52]⟩,
  ⟨(2690,2732),[24]⟩,
  ⟨(2695,2739),[26]⟩,
  ⟨(2701,2743),[49]⟩,
  ⟨(2704,2748),[47]⟩,
  ⟨(2705,2748),[38]⟩,
  ⟨(2706,2750),[45]⟩,
  ⟨(2709,2753),[21]⟩,
  ⟨(2709,2783),[54]⟩,
  ⟨(2714,2788),[28]⟩,
  ⟨(2721,2764),[35]⟩,
  ⟨(2722,2766),[55]⟩,
  ⟨(2782,2795),[34]⟩,
  ⟨(2815,2829),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1373
