module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1609
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 362), (343, 357), (349, 353), (271, 302), (289, 292), (265, 316), (311, 281), (289, 300), (302, 280), (293, 281), (308, 276), (298, 294), (299, 282), (299, 290), (286, 301)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1431,1490),[50]⟩,
  ⟨(1450,1451),[40]⟩,
  ⟨(1453,1461),[18]⟩,
  ⟨(1453,1475),[6]⟩,
  ⟨(1455,1463),[44]⟩,
  ⟨(1463,1472),[13]⟩,
  ⟨(1514,1618),[29]⟩,
  ⟨(1557,1600),[7]⟩,
  ⟨(1559,1593),[15]⟩,
  ⟨(1569,1581),[3]⟩,
  ⟨(1578,1592),[0]⟩,
  ⟨(1582,1584),[1]⟩,
  ⟨(1724,1783),[56]⟩,
  ⟨(1728,1762),[31]⟩,
  ⟨(1732,1758),[19]⟩,
  ⟨(1751,1772),[8]⟩,
  ⟨(1836,1903),[11]⟩,
  ⟨(1843,1903),[5]⟩,
  ⟨(1847,1883),[43]⟩,
  ⟨(1854,1898),[2]⟩,
  ⟨(1855,1872),[36]⟩,
  ⟨(1861,1879),[16]⟩,
  ⟨(2306,2366),[48]⟩,
  ⟨(2327,2340),[39]⟩,
  ⟨(2327,2344),[27]⟩,
  ⟨(2406,2496),[30]⟩,
  ⟨(2411,2463),[33]⟩,
  ⟨(2418,2487),[23]⟩,
  ⟨(2423,2490),[51]⟩,
  ⟨(2425,2475),[46]⟩,
  ⟨(2428,2493),[14]⟩,
  ⟨(2440,2467),[53]⟩,
  ⟨(2446,2456),[22]⟩,
  ⟨(2449,2456),[41]⟩,
  ⟨(2451,2459),[17]⟩,
  ⟨(2455,2461),[4]⟩,
  ⟨(2455,2468),[9]⟩,
  ⟨(2605,2635),[34]⟩,
  ⟨(2631,2632),[25]⟩,
  ⟨(2684,2792),[32]⟩,
  ⟨(2711,2772),[26]⟩,
  ⟨(2711,2780),[28]⟩,
  ⟨(2713,2792),[10]⟩,
  ⟨(2714,2789),[55]⟩,
  ⟨(2724,2758),[20]⟩,
  ⟨(2726,2765),[42]⟩,
  ⟨(2726,2769),[54]⟩,
  ⟨(2728,2781),[12]⟩,
  ⟨(2729,2766),[52]⟩,
  ⟨(2730,2746),[47]⟩,
  ⟨(2730,2755),[38]⟩,
  ⟨(2730,2764),[21]⟩,
  ⟨(2731,2747),[35]⟩,
  ⟨(2732,2765),[24]⟩,
  ⟨(2735,2758),[37]⟩,
  ⟨(2736,2744),[49]⟩,
  ⟨(2745,2751),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1609
