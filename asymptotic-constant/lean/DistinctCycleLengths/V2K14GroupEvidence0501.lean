module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R501
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 253), (252, 253), (252, 253), (312, 313), (308, 309), (324, 325), (329, 330), (326, 328), (311, 310), (315, 315), (324, 325), (324, 325), (324, 325), (324, 325), (288, 288)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1447,1450),[3]⟩,
  ⟨(1447,1452),[0]⟩,
  ⟨(1455,1459),[29]⟩,
  ⟨(1463,1466),[7]⟩,
  ⟨(1465,1470),[1]⟩,
  ⟨(1466,1472),[15]⟩,
  ⟨(1556,1560),[18]⟩,
  ⟨(1573,1576),[6]⟩,
  ⟨(1580,1583),[44]⟩,
  ⟨(1583,1587),[40]⟩,
  ⟨(1600,1603),[50]⟩,
  ⟨(1625,1630),[13]⟩,
  ⟨(1750,1756),[2]⟩,
  ⟨(1757,1762),[16]⟩,
  ⟨(1766,1769),[36]⟩,
  ⟨(1784,1790),[11]⟩,
  ⟨(1792,1796),[5]⟩,
  ⟨(1793,1799),[43]⟩,
  ⟨(1899,1903),[56]⟩,
  ⟨(1902,1906),[8]⟩,
  ⟨(1905,1910),[19]⟩,
  ⟨(1912,1917),[31]⟩,
  ⟨(2387,2392),[22]⟩,
  ⟨(2387,2393),[46]⟩,
  ⟨(2390,2396),[4]⟩,
  ⟨(2395,2399),[51]⟩,
  ⟨(2398,2403),[33]⟩,
  ⟨(2398,2405),[30]⟩,
  ⟨(2414,2422),[14]⟩,
  ⟨(2424,2430),[9]⟩,
  ⟨(2425,2432),[23]⟩,
  ⟨(2425,2433),[53]⟩,
  ⟨(2427,2436),[17]⟩,
  ⟨(2432,2439),[41]⟩,
  ⟨(2508,2513),[39]⟩,
  ⟨(2533,2540),[27]⟩,
  ⟨(2577,2583),[48]⟩,
  ⟨(2698,2703),[52]⟩,
  ⟨(2700,2706),[20]⟩,
  ⟨(2701,2709),[32]⟩,
  ⟨(2709,2715),[37]⟩,
  ⟨(2709,2716),[10]⟩,
  ⟨(2714,2719),[49]⟩,
  ⟨(2716,2722),[24]⟩,
  ⟨(2716,2723),[54]⟩,
  ⟨(2717,2725),[42]⟩,
  ⟨(2724,2732),[28]⟩,
  ⟨(2727,2733),[38]⟩,
  ⟨(2727,2736),[12]⟩,
  ⟨(2736,2743),[47]⟩,
  ⟨(2743,2749),[35]⟩,
  ⟨(2746,2756),[26]⟩,
  ⟨(2754,2762),[21]⟩,
  ⟨(2754,2763),[45]⟩,
  ⟨(2770,2779),[55]⟩,
  ⟨(2837,2843),[34]⟩,
  ⟨(2882,2890),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R501
