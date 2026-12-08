module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1047
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(240, 242), (300, 301), (298, 301), (276, 264), (245, 252), (312, 313), (312, 313), (336, 342), (312, 303), (312, 313), (338, 342), (300, 308), (323, 309), (317, 308), (312, 313)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1407,1418),[3]⟩,
  ⟨(1414,1416),[1]⟩,
  ⟨(1433,1440),[29]⟩,
  ⟨(1446,1456),[40]⟩,
  ⟨(1479,1488),[18]⟩,
  ⟨(1488,1491),[15]⟩,
  ⟨(1522,1526),[7]⟩,
  ⟨(1551,1564),[13]⟩,
  ⟨(1558,1570),[0]⟩,
  ⟨(1575,1600),[6]⟩,
  ⟨(1586,1594),[44]⟩,
  ⟨(1598,1608),[50]⟩,
  ⟨(1720,1725),[11]⟩,
  ⟨(1731,1738),[36]⟩,
  ⟨(1748,1758),[2]⟩,
  ⟨(1763,1774),[31]⟩,
  ⟨(1775,1778),[16]⟩,
  ⟨(1812,1830),[19]⟩,
  ⟨(1835,1862),[5]⟩,
  ⟨(1884,1892),[8]⟩,
  ⟨(1893,1902),[56]⟩,
  ⟨(1896,1912),[43]⟩,
  ⟨(2336,2340),[9]⟩,
  ⟨(2356,2378),[33]⟩,
  ⟨(2358,2380),[41]⟩,
  ⟨(2375,2380),[4]⟩,
  ⟨(2376,2384),[46]⟩,
  ⟨(2382,2416),[22]⟩,
  ⟨(2392,2409),[53]⟩,
  ⟨(2398,2401),[30]⟩,
  ⟨(2403,2410),[39]⟩,
  ⟨(2414,2415),[23]⟩,
  ⟨(2414,2418),[27]⟩,
  ⟨(2422,2423),[17]⟩,
  ⟨(2484,2494),[51]⟩,
  ⟨(2495,2498),[14]⟩,
  ⟨(2543,2562),[48]⟩,
  ⟨(2663,2672),[38]⟩,
  ⟨(2666,2702),[35]⟩,
  ⟨(2674,2682),[10, 52]⟩,
  ⟨(2678,2693),[12]⟩,
  ⟨(2682,2693),[54]⟩,
  ⟨(2698,2716),[20]⟩,
  ⟨(2699,2700),[24, 37]⟩,
  ⟨(2700,2714),[42]⟩,
  ⟨(2700,2718),[28]⟩,
  ⟨(2707,2708),[32]⟩,
  ⟨(2710,2726),[45]⟩,
  ⟨(2717,2718),[47]⟩,
  ⟨(2722,2740),[34]⟩,
  ⟨(2724,2754),[21]⟩,
  ⟨(2728,2732),[26]⟩,
  ⟨(2745,2748),[25]⟩,
  ⟨(2803,2824),[49]⟩,
  ⟨(2836,2837),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1047
