module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1569
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 266), (249, 249), (277, 266), (313, 308), (304, 305), (293, 301), (296, 303), (315, 317), (317, 313), (318, 317), (323, 322), (324, 324), (321, 321), (322, 321), (285, 286)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1421,1422),[0]⟩,
  ⟨(1441,1450),[29]⟩,
  ⟨(1444,1448),[1]⟩,
  ⟨(1453,1460),[7]⟩,
  ⟨(1471,1496),[3]⟩,
  ⟨(1479,1505),[15]⟩,
  ⟨(1515,1529),[44]⟩,
  ⟨(1542,1547),[18]⟩,
  ⟨(1556,1570),[13]⟩,
  ⟨(1558,1560),[6]⟩,
  ⟨(1575,1580),[40]⟩,
  ⟨(1593,1597),[50]⟩,
  ⟨(1734,1743),[16]⟩,
  ⟨(1761,1780),[2]⟩,
  ⟨(1766,1768),[11]⟩,
  ⟨(1772,1775),[43]⟩,
  ⟨(1773,1782),[5]⟩,
  ⟨(1794,1826),[36]⟩,
  ⟨(1830,1844),[8]⟩,
  ⟨(1846,1855),[31]⟩,
  ⟨(1886,1893),[19]⟩,
  ⟨(1891,1893),[56]⟩,
  ⟨(2360,2364),[4]⟩,
  ⟨(2364,2374),[30]⟩,
  ⟨(2367,2371),[46]⟩,
  ⟨(2380,2389),[51]⟩,
  ⟨(2380,2392),[33]⟩,
  ⟨(2385,2386),[14]⟩,
  ⟨(2391,2399),[17]⟩,
  ⟨(2399,2410),[9]⟩,
  ⟨(2400,2411),[23]⟩,
  ⟨(2403,2435),[22]⟩,
  ⟨(2409,2420),[41]⟩,
  ⟨(2438,2459),[53]⟩,
  ⟨(2459,2470),[27]⟩,
  ⟨(2491,2498),[39]⟩,
  ⟨(2505,2515),[48]⟩,
  ⟨(2670,2676),[32]⟩,
  ⟨(2673,2685),[20]⟩,
  ⟨(2682,2686),[10]⟩,
  ⟨(2683,2694),[37]⟩,
  ⟨(2689,2692),[12]⟩,
  ⟨(2689,2705),[24]⟩,
  ⟨(2693,2697),[54]⟩,
  ⟨(2696,2705),[49]⟩,
  ⟨(2698,2707),[28]⟩,
  ⟨(2706,2720),[38]⟩,
  ⟨(2711,2717),[47]⟩,
  ⟨(2713,2719),[26]⟩,
  ⟨(2716,2734),[35]⟩,
  ⟨(2718,2725),[45]⟩,
  ⟨(2720,2733),[21]⟩,
  ⟨(2720,2747),[52]⟩,
  ⟨(2726,2752),[42]⟩,
  ⟨(2740,2745),[55]⟩,
  ⟨(2762,2771),[34]⟩,
  ⟨(2807,2814),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1569
