module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1616
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(352, 350), (357, 358), (349, 359), (290, 292), (288, 293), (299, 290), (292, 286), (282, 301), (289, 292), (290, 292), (293, 294), (302, 281), (274, 294), (291, 294), (288, 299)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1424,1480),[6]⟩,
  ⟨(1444,1452),[40]⟩,
  ⟨(1445,1458),[13]⟩,
  ⟨(1450,1472),[18]⟩,
  ⟨(1456,1460),[50]⟩,
  ⟨(1461,1462),[44]⟩,
  ⟨(1552,1588),[3]⟩,
  ⟨(1566,1596),[15]⟩,
  ⟨(1568,1603),[0]⟩,
  ⟨(1580,1581),[1]⟩,
  ⟨(1580,1596),[7]⟩,
  ⟨(1582,1588),[29]⟩,
  ⟨(1716,1766),[19]⟩,
  ⟨(1738,1754),[56]⟩,
  ⟨(1747,1750),[31]⟩,
  ⟨(1749,1752),[8]⟩,
  ⟨(1850,1896),[2]⟩,
  ⟨(1852,1883),[5]⟩,
  ⟨(1866,1872),[11, 36]⟩,
  ⟨(1870,1894),[43]⟩,
  ⟨(1872,1879),[16]⟩,
  ⟨(2310,2343),[48]⟩,
  ⟨(2320,2344),[39]⟩,
  ⟨(2326,2329),[27]⟩,
  ⟨(2422,2473),[4]⟩,
  ⟨(2426,2474),[22]⟩,
  ⟨(2430,2464),[53]⟩,
  ⟨(2436,2470),[33]⟩,
  ⟨(2442,2469),[30]⟩,
  ⟨(2442,2476),[14]⟩,
  ⟨(2442,2477),[17]⟩,
  ⟨(2445,2462),[9]⟩,
  ⟨(2447,2448),[41]⟩,
  ⟨(2458,2464),[23]⟩,
  ⟨(2458,2470),[46]⟩,
  ⟨(2460,2461),[51]⟩,
  ⟨(2592,2639),[34]⟩,
  ⟨(2623,2626),[25]⟩,
  ⟨(2718,2762),[42]⟩,
  ⟨(2720,2761),[21]⟩,
  ⟨(2720,2767),[20]⟩,
  ⟨(2724,2764),[47]⟩,
  ⟨(2726,2749),[35]⟩,
  ⟨(2726,2753),[12]⟩,
  ⟨(2730,2759),[55]⟩,
  ⟨(2730,2772),[49]⟩,
  ⟨(2734,2762),[26]⟩,
  ⟨(2734,2778),[32]⟩,
  ⟨(2736,2747),[54]⟩,
  ⟨(2736,2759),[45]⟩,
  ⟨(2742,2751),[37]⟩,
  ⟨(2742,2754),[52]⟩,
  ⟨(2743,2754),[24]⟩,
  ⟨(2746,2752),[28]⟩,
  ⟨(2747,2748),[38]⟩,
  ⟨(2748,2758),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1616
