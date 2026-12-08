module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1199
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(360, 362), (336, 362), (348, 376), (292, 294), (300, 273), (259, 290), (300, 278), (312, 314), (286, 290), (288, 290), (289, 289), (312, 295), (287, 291), (287, 267), (290, 290)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1413,1458),[18]⟩,
  ⟨(1421,1445),[13]⟩,
  ⟨(1426,1437),[44]⟩,
  ⟨(1443,1479),[40]⟩,
  ⟨(1452,1462),[6]⟩,
  ⟨(1478,1487),[50]⟩,
  ⟨(1535,1598),[29]⟩,
  ⟨(1541,1613),[7]⟩,
  ⟨(1542,1583),[1]⟩,
  ⟨(1581,1592),[3]⟩,
  ⟨(1586,1620),[0]⟩,
  ⟨(1601,1635),[15]⟩,
  ⟨(1692,1726),[31]⟩,
  ⟨(1722,1753),[56]⟩,
  ⟨(1751,1766),[19]⟩,
  ⟨(1757,1759),[8]⟩,
  ⟨(1832,1921),[43]⟩,
  ⟨(1844,1864),[5]⟩,
  ⟨(1854,1873),[11]⟩,
  ⟨(1867,1875),[16]⟩,
  ⟨(1882,1897),[2]⟩,
  ⟨(1886,1907),[36]⟩,
  ⟨(2300,2329),[27]⟩,
  ⟨(2308,2309),[48]⟩,
  ⟨(2313,2367),[39]⟩,
  ⟨(2396,2466),[33]⟩,
  ⟨(2409,2423),[46]⟩,
  ⟨(2431,2452),[9]⟩,
  ⟨(2431,2485),[14]⟩,
  ⟨(2439,2459),[22]⟩,
  ⟨(2439,2462),[41]⟩,
  ⟨(2446,2496),[23]⟩,
  ⟨(2449,2470),[51]⟩,
  ⟨(2449,2494),[30]⟩,
  ⟨(2453,2464),[17]⟩,
  ⟨(2460,2471),[4]⟩,
  ⟨(2490,2496),[53]⟩,
  ⟨(2590,2637),[25]⟩,
  ⟨(2610,2614),[34]⟩,
  ⟨(2670,2745),[49]⟩,
  ⟨(2707,2738),[35]⟩,
  ⟨(2712,2740),[28]⟩,
  ⟨(2712,2756),[32]⟩,
  ⟨(2717,2761),[47]⟩,
  ⟨(2725,2749),[38]⟩,
  ⟨(2728,2743),[20]⟩,
  ⟨(2730,2762),[54]⟩,
  ⟨(2732,2760),[52]⟩,
  ⟨(2735,2784),[26]⟩,
  ⟨(2736,2764),[24]⟩,
  ⟨(2739,2743),[45]⟩,
  ⟨(2742,2743),[10]⟩,
  ⟨(2747,2749),[21]⟩,
  ⟨(2759,2762),[55]⟩,
  ⟨(2768,2769),[12]⟩,
  ⟨(2775,2776),[37]⟩,
  ⟨(2776,2779),[42]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1199
