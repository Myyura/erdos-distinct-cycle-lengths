module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1071
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 315), (252, 228), (313, 315), (310, 313), (307, 308), (248, 249), (239, 241), (333, 311), (306, 312), (293, 304), (323, 324), (322, 325), (325, 326), (328, 329), (312, 312)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1407,1449),[0]⟩,
  ⟨(1409,1416),[29]⟩,
  ⟨(1415,1430),[44]⟩,
  ⟨(1421,1439),[1]⟩,
  ⟨(1429,1441),[7]⟩,
  ⟨(1462,1470),[13]⟩,
  ⟨(1557,1576),[40]⟩,
  ⟨(1564,1576),[3]⟩,
  ⟨(1576,1577),[50]⟩,
  ⟨(1578,1592),[15]⟩,
  ⟨(1580,1586),[18]⟩,
  ⟨(1590,1604),[6]⟩,
  ⟨(1725,1744),[31]⟩,
  ⟨(1731,1762),[43]⟩,
  ⟨(1733,1749),[16]⟩,
  ⟨(1750,1760),[8]⟩,
  ⟨(1751,1763),[5]⟩,
  ⟨(1751,1767),[11]⟩,
  ⟨(1857,1884),[36]⟩,
  ⟨(1890,1906),[2]⟩,
  ⟨(1894,1904),[19]⟩,
  ⟨(1903,1920),[56]⟩,
  ⟨(2353,2387),[4]⟩,
  ⟨(2354,2355),[33]⟩,
  ⟨(2360,2361),[30, 51]⟩,
  ⟨(2369,2376),[46]⟩,
  ⟨(2369,2405),[17]⟩,
  ⟨(2376,2394),[9]⟩,
  ⟨(2377,2407),[23]⟩,
  ⟨(2381,2382),[41]⟩,
  ⟨(2386,2398),[27]⟩,
  ⟨(2395,2396),[48]⟩,
  ⟨(2395,2433),[14]⟩,
  ⟨(2511,2514),[39]⟩,
  ⟨(2528,2529),[53]⟩,
  ⟨(2530,2546),[22]⟩,
  ⟨(2661,2680),[37]⟩,
  ⟨(2669,2696),[32]⟩,
  ⟨(2670,2675),[38]⟩,
  ⟨(2673,2676),[34]⟩,
  ⟨(2675,2704),[35]⟩,
  ⟨(2677,2700),[47]⟩,
  ⟨(2679,2687),[20]⟩,
  ⟨(2683,2686),[54]⟩,
  ⟨(2686,2706),[24]⟩,
  ⟨(2689,2721),[10]⟩,
  ⟨(2696,2697),[45]⟩,
  ⟨(2699,2700),[49]⟩,
  ⟨(2699,2729),[21]⟩,
  ⟨(2699,2733),[26]⟩,
  ⟨(2702,2712),[12]⟩,
  ⟨(2703,2728),[55]⟩,
  ⟨(2712,2716),[25]⟩,
  ⟨(2721,2733),[28]⟩,
  ⟨(2817,2844),[52]⟩,
  ⟨(2849,2850),[42]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1071
