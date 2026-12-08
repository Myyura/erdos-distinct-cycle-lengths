module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1560
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 264), (248, 247), (257, 262), (310, 319), (318, 319), (308, 293), (303, 301), (309, 309), (314, 312), (316, 308), (323, 313), (316, 316), (316, 320), (311, 316), (316, 321)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1430,1443),[7]⟩,
  ⟨(1431,1433),[29]⟩,
  ⟨(1431,1447),[1]⟩,
  ⟨(1433,1440),[0]⟩,
  ⟨(1450,1467),[15]⟩,
  ⟨(1456,1477),[3]⟩,
  ⟨(1536,1566),[44]⟩,
  ⟨(1546,1554),[13]⟩,
  ⟨(1558,1578),[50]⟩,
  ⟨(1566,1578),[6]⟩,
  ⟨(1576,1582),[40]⟩,
  ⟨(1578,1588),[18]⟩,
  ⟨(1732,1761),[43]⟩,
  ⟨(1749,1758),[5]⟩,
  ⟨(1751,1765),[16]⟩,
  ⟨(1757,1759),[11]⟩,
  ⟨(1762,1791),[2]⟩,
  ⟨(1764,1781),[36]⟩,
  ⟨(1852,1866),[8]⟩,
  ⟨(1856,1866),[31]⟩,
  ⟨(1890,1892),[19]⟩,
  ⟨(1894,1898),[56]⟩,
  ⟨(2370,2377),[30]⟩,
  ⟨(2371,2391),[41]⟩,
  ⟨(2373,2379),[23]⟩,
  ⟨(2375,2393),[4]⟩,
  ⟨(2378,2383),[9]⟩,
  ⟨(2379,2386),[17]⟩,
  ⟨(2380,2387),[33]⟩,
  ⟨(2380,2393),[51]⟩,
  ⟨(2381,2384),[14]⟩,
  ⟨(2381,2391),[46]⟩,
  ⟨(2398,2427),[22]⟩,
  ⟨(2406,2411),[53]⟩,
  ⟨(2472,2500),[48]⟩,
  ⟨(2502,2510),[27]⟩,
  ⟨(2510,2520),[39]⟩,
  ⟨(2683,2697),[37]⟩,
  ⟨(2685,2696),[45]⟩,
  ⟨(2685,2701),[21]⟩,
  ⟨(2685,2703),[47]⟩,
  ⟨(2686,2695),[35]⟩,
  ⟨(2691,2697),[10]⟩,
  ⟨(2692,2699),[55]⟩,
  ⟨(2692,2709),[49]⟩,
  ⟨(2693,2694),[32]⟩,
  ⟨(2693,2700),[38]⟩,
  ⟨(2694,2705),[12]⟩,
  ⟨(2698,2701),[24]⟩,
  ⟨(2698,2705),[26]⟩,
  ⟨(2699,2709),[28]⟩,
  ⟨(2702,2735),[42]⟩,
  ⟨(2705,2714),[20]⟩,
  ⟨(2707,2709),[54]⟩,
  ⟨(2722,2731),[52]⟩,
  ⟨(2798,2812),[25]⟩,
  ⟨(2802,2810),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1560
