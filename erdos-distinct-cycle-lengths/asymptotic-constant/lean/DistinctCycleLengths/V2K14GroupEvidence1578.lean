module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1578
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 283), (242, 244), (256, 277), (320, 316), (312, 322), (304, 284), (300, 291), (292, 292), (320, 328), (328, 324), (317, 321), (312, 324), (313, 318), (319, 312), (320, 321)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1410,1425),[0]⟩,
  ⟨(1425,1452),[1]⟩,
  ⟨(1434,1457),[7]⟩,
  ⟨(1437,1489),[15]⟩,
  ⟨(1446,1451),[29]⟩,
  ⟨(1453,1528),[3]⟩,
  ⟨(1529,1548),[13]⟩,
  ⟨(1541,1569),[44]⟩,
  ⟨(1564,1571),[6]⟩,
  ⟨(1569,1589),[50]⟩,
  ⟨(1585,1604),[40]⟩,
  ⟨(1588,1592),[18]⟩,
  ⟨(1735,1775),[11]⟩,
  ⟨(1739,1742),[43]⟩,
  ⟨(1750,1770),[5]⟩,
  ⟨(1751,1776),[16]⟩,
  ⟨(1751,1807),[2]⟩,
  ⟨(1788,1852),[36]⟩,
  ⟨(1840,1848),[8]⟩,
  ⟨(1849,1883),[31]⟩,
  ⟨(1874,1897),[19]⟩,
  ⟨(1909,1920),[56]⟩,
  ⟨(2351,2399),[4]⟩,
  ⟨(2358,2372),[14]⟩,
  ⟨(2358,2375),[17]⟩,
  ⟨(2359,2392),[23]⟩,
  ⟨(2372,2388),[30]⟩,
  ⟨(2375,2421),[9]⟩,
  ⟨(2382,2461),[53]⟩,
  ⟨(2386,2412),[41]⟩,
  ⟨(2394,2411),[46]⟩,
  ⟨(2395,2413),[33]⟩,
  ⟨(2395,2430),[51]⟩,
  ⟨(2417,2476),[22]⟩,
  ⟨(2470,2493),[48]⟩,
  ⟨(2497,2498),[27]⟩,
  ⟨(2523,2539),[39]⟩,
  ⟨(2661,2712),[12]⟩,
  ⟨(2668,2698),[26]⟩,
  ⟨(2673,2710),[10]⟩,
  ⟨(2675,2705),[21]⟩,
  ⟨(2679,2703),[55]⟩,
  ⟨(2680,2706),[45]⟩,
  ⟨(2680,2716),[47]⟩,
  ⟨(2686,2723),[37]⟩,
  ⟨(2692,2693),[32]⟩,
  ⟨(2696,2748),[54]⟩,
  ⟨(2699,2723),[28]⟩,
  ⟨(2700,2738),[20]⟩,
  ⟨(2701,2745),[24]⟩,
  ⟨(2709,2738),[38]⟩,
  ⟨(2712,2733),[35]⟩,
  ⟨(2712,2767),[42]⟩,
  ⟨(2719,2729),[49]⟩,
  ⟨(2736,2812),[52]⟩,
  ⟨(2790,2796),[25]⟩,
  ⟨(2796,2809),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1578
