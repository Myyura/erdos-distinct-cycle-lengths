module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1515
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(249, 248), (292, 325), (302, 313), (252, 264), (261, 252), (316, 323), (324, 315), (303, 319), (312, 325), (316, 321), (314, 313), (314, 320), (319, 309), (327, 304), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1420,1457),[15]⟩,
  ⟨(1425,1481),[29]⟩,
  ⟨(1443,1447),[3]⟩,
  ⟨(1444,1453),[1]⟩,
  ⟨(1448,1468),[18]⟩,
  ⟨(1462,1466),[40]⟩,
  ⟨(1535,1587),[0]⟩,
  ⟨(1536,1606),[7]⟩,
  ⟨(1559,1598),[50]⟩,
  ⟨(1571,1600),[13]⟩,
  ⟨(1572,1575),[6]⟩,
  ⟨(1584,1587),[44]⟩,
  ⟨(1745,1780),[16]⟩,
  ⟨(1745,1791),[36]⟩,
  ⟨(1751,1756),[2]⟩,
  ⟨(1751,1777),[11]⟩,
  ⟨(1761,1782),[19]⟩,
  ⟨(1779,1796),[31]⟩,
  ⟨(1843,1914),[43]⟩,
  ⟨(1876,1891),[5]⟩,
  ⟨(1882,1904),[56]⟩,
  ⟨(1883,1917),[8]⟩,
  ⟨(2352,2437),[23]⟩,
  ⟨(2370,2432),[33]⟩,
  ⟨(2374,2408),[4]⟩,
  ⟨(2375,2405),[17]⟩,
  ⟨(2376,2418),[30]⟩,
  ⟨(2378,2395),[53]⟩,
  ⟨(2389,2391),[22]⟩,
  ⟨(2389,2401),[46]⟩,
  ⟨(2393,2406),[41]⟩,
  ⟨(2399,2420),[39]⟩,
  ⟨(2400,2405),[9]⟩,
  ⟨(2411,2414),[27]⟩,
  ⟨(2487,2528),[14]⟩,
  ⟨(2488,2547),[51]⟩,
  ⟨(2529,2531),[48]⟩,
  ⟨(2673,2738),[26]⟩,
  ⟨(2676,2752),[37]⟩,
  ⟨(2682,2735),[47]⟩,
  ⟨(2683,2736),[32]⟩,
  ⟨(2688,2731),[10]⟩,
  ⟨(2690,2731),[20]⟩,
  ⟨(2692,2722),[21]⟩,
  ⟨(2696,2713),[42]⟩,
  ⟨(2697,2721),[28]⟩,
  ⟨(2697,2736),[24]⟩,
  ⟨(2700,2739),[38]⟩,
  ⟨(2702,2714),[12]⟩,
  ⟨(2703,2718),[54]⟩,
  ⟨(2708,2712),[45]⟩,
  ⟨(2709,2711),[52]⟩,
  ⟨(2717,2722),[35]⟩,
  ⟨(2717,2743),[34]⟩,
  ⟨(2723,2735),[25]⟩,
  ⟨(2811,2839),[55]⟩,
  ⟨(2812,2848),[49]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1515
