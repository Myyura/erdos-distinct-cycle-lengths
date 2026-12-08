module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1494
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(253, 261), (246, 250), (256, 262), (318, 317), (317, 319), (311, 302), (309, 302), (312, 313), (315, 314), (318, 317), (318, 319), (319, 323), (318, 319), (318, 320), (316, 317)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1439,1444),[0]⟩,
  ⟨(1443,1452),[1]⟩,
  ⟨(1446,1447),[29]⟩,
  ⟨(1447,1451),[7]⟩,
  ⟨(1457,1472),[15]⟩,
  ⟨(1459,1475),[3]⟩,
  ⟨(1557,1572),[44]⟩,
  ⟨(1566,1575),[13]⟩,
  ⟨(1579,1583),[6]⟩,
  ⟨(1582,1586),[50]⟩,
  ⟨(1587,1592),[18]⟩,
  ⟨(1590,1595),[40]⟩,
  ⟨(1760,1766),[16]⟩,
  ⟨(1761,1763),[43]⟩,
  ⟨(1762,1767),[5]⟩,
  ⟨(1764,1774),[11]⟩,
  ⟨(1772,1792),[2]⟩,
  ⟨(1779,1794),[36]⟩,
  ⟨(1871,1882),[8]⟩,
  ⟨(1877,1891),[31]⟩,
  ⟨(1898,1901),[19]⟩,
  ⟨(1907,1915),[56]⟩,
  ⟨(2386,2395),[4]⟩,
  ⟨(2391,2393),[30]⟩,
  ⟨(2392,2399),[23]⟩,
  ⟨(2394,2402),[17]⟩,
  ⟨(2396,2406),[14]⟩,
  ⟨(2397,2404),[51]⟩,
  ⟨(2397,2405),[46]⟩,
  ⟨(2398,2403),[9]⟩,
  ⟨(2399,2400),[33]⟩,
  ⟨(2399,2409),[41]⟩,
  ⟨(2411,2433),[53]⟩,
  ⟨(2412,2429),[22]⟩,
  ⟨(2506,2519),[48]⟩,
  ⟨(2518,2526),[27]⟩,
  ⟨(2533,2540),[39]⟩,
  ⟨(2706,2714),[37]⟩,
  ⟨(2707,2715),[21]⟩,
  ⟨(2707,2719),[10]⟩,
  ⟨(2708,2714),[47]⟩,
  ⟨(2711,2718),[12]⟩,
  ⟨(2712,2715),[45]⟩,
  ⟨(2712,2717),[32]⟩,
  ⟨(2713,2719),[20]⟩,
  ⟨(2714,2716),[35]⟩,
  ⟨(2714,2725),[55]⟩,
  ⟨(2714,2727),[54]⟩,
  ⟨(2715,2717),[24]⟩,
  ⟨(2715,2724),[26]⟩,
  ⟨(2716,2720),[49]⟩,
  ⟨(2716,2724),[38]⟩,
  ⟨(2717,2728),[28]⟩,
  ⟨(2728,2749),[42]⟩,
  ⟨(2730,2752),[52]⟩,
  ⟨(2820,2834),[34]⟩,
  ⟨(2829,2837),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1494
