module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1601
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 249), (303, 261), (293, 251), (250, 302), (281, 294), (329, 317), (335, 301), (301, 318), (302, 317), (322, 323), (304, 320), (302, 328), (331, 290), (321, 306), (311, 333)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1389,1440),[15]⟩,
  ⟨(1401,1448),[3]⟩,
  ⟨(1411,1481),[1]⟩,
  ⟨(1445,1452),[29]⟩,
  ⟨(1464,1543),[0]⟩,
  ⟨(1467,1555),[18]⟩,
  ⟨(1474,1529),[7]⟩,
  ⟨(1486,1537),[40]⟩,
  ⟨(1531,1606),[50]⟩,
  ⟨(1542,1618),[13]⟩,
  ⟨(1564,1566),[6]⟩,
  ⟨(1594,1601),[44]⟩,
  ⟨(1710,1770),[36]⟩,
  ⟨(1726,1885),[5]⟩,
  ⟨(1739,1787),[11]⟩,
  ⟨(1744,1766),[16]⟩,
  ⟨(1748,1751),[2]⟩,
  ⟨(1769,1841),[19]⟩,
  ⟨(1790,1852),[43]⟩,
  ⟨(1838,1843),[31]⟩,
  ⟨(1880,1914),[8]⟩,
  ⟨(1891,1900),[56]⟩,
  ⟨(2332,2412),[23]⟩,
  ⟨(2353,2368),[22]⟩,
  ⟨(2353,2388),[17]⟩,
  ⟨(2355,2411),[33]⟩,
  ⟨(2360,2405),[41]⟩,
  ⟨(2363,2404),[9]⟩,
  ⟨(2363,2405),[4]⟩,
  ⟨(2373,2375),[53]⟩,
  ⟨(2382,2394),[30]⟩,
  ⟨(2390,2521),[39]⟩,
  ⟨(2403,2412),[46]⟩,
  ⟨(2404,2491),[14]⟩,
  ⟨(2434,2472),[51]⟩,
  ⟨(2443,2485),[27]⟩,
  ⟨(2492,2545),[48]⟩,
  ⟨(2656,2724),[35]⟩,
  ⟨(2664,2688),[21]⟩,
  ⟨(2667,2718),[24]⟩,
  ⟨(2667,2732),[37]⟩,
  ⟨(2669,2710),[20]⟩,
  ⟨(2672,2700),[42]⟩,
  ⟨(2677,2721),[52]⟩,
  ⟨(2679,2727),[45]⟩,
  ⟨(2681,2694),[26]⟩,
  ⟨(2681,2724),[12]⟩,
  ⟨(2683,2709),[38]⟩,
  ⟨(2689,2714),[47]⟩,
  ⟨(2691,2723),[10]⟩,
  ⟨(2692,2706),[28]⟩,
  ⟨(2698,2812),[55]⟩,
  ⟨(2699,2730),[54]⟩,
  ⟨(2705,2711),[32]⟩,
  ⟨(2718,2816),[49]⟩,
  ⟨(2725,2803),[25]⟩,
  ⟨(2762,2795),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1601
