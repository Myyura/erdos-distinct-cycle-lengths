module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1626
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 247), (307, 308), (320, 302), (237, 233), (312, 279), (306, 326), (317, 319), (314, 316), (317, 319), (319, 320), (304, 326), (317, 321), (317, 320), (319, 320), (318, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1414,1434),[29]⟩,
  ⟨(1420,1424),[15]⟩,
  ⟨(1467,1511),[3]⟩,
  ⟨(1473,1500),[1]⟩,
  ⟨(1473,1502),[40]⟩,
  ⟨(1478,1490),[18]⟩,
  ⟨(1564,1611),[44]⟩,
  ⟨(1565,1576),[0]⟩,
  ⟨(1567,1576),[7]⟩,
  ⟨(1571,1602),[50]⟩,
  ⟨(1576,1606),[13]⟩,
  ⟨(1585,1595),[6]⟩,
  ⟨(1728,1753),[16]⟩,
  ⟨(1742,1755),[36]⟩,
  ⟨(1784,1828),[2]⟩,
  ⟨(1793,1801),[19]⟩,
  ⟨(1797,1810),[31]⟩,
  ⟨(1801,1804),[11]⟩,
  ⟨(1870,1898),[43]⟩,
  ⟨(1888,1897),[5]⟩,
  ⟨(1889,1921),[8]⟩,
  ⟨(1894,1927),[56]⟩,
  ⟨(2347,2396),[23]⟩,
  ⟨(2376,2383),[30]⟩,
  ⟨(2377,2387),[22]⟩,
  ⟨(2378,2388),[41]⟩,
  ⟨(2403,2430),[17]⟩,
  ⟨(2407,2435),[33]⟩,
  ⟨(2428,2444),[27]⟩,
  ⟨(2428,2447),[4]⟩,
  ⟨(2428,2453),[39]⟩,
  ⟨(2430,2446),[46]⟩,
  ⟨(2431,2448),[53]⟩,
  ⟨(2433,2453),[9]⟩,
  ⟨(2513,2566),[48]⟩,
  ⟨(2518,2533),[14]⟩,
  ⟨(2519,2535),[51]⟩,
  ⟨(2670,2721),[28]⟩,
  ⟨(2677,2708),[21]⟩,
  ⟨(2681,2713),[24]⟩,
  ⟨(2691,2703),[37]⟩,
  ⟨(2697,2706),[35]⟩,
  ⟨(2699,2706),[42]⟩,
  ⟨(2721,2765),[38]⟩,
  ⟨(2724,2752),[32]⟩,
  ⟨(2726,2749),[20]⟩,
  ⟨(2731,2734),[26]⟩,
  ⟨(2741,2761),[47]⟩,
  ⟨(2743,2759),[25]⟩,
  ⟨(2750,2766),[12]⟩,
  ⟨(2752,2757),[34]⟩,
  ⟨(2754,2771),[52]⟩,
  ⟨(2755,2756),[10, 45]⟩,
  ⟨(2756,2760),[54]⟩,
  ⟨(2827,2861),[49]⟩,
  ⟨(2834,2852),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1626
