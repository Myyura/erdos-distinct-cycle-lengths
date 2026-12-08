module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R493
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 246), (245, 246), (245, 246), (317, 318), (317, 318), (317, 318), (317, 318), (298, 300), (325, 324), (322, 322), (317, 318), (317, 318), (317, 318), (317, 318), (320, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1422,1428),[15]⟩,
  ⟨(1425,1430),[0]⟩,
  ⟨(1441,1446),[1]⟩,
  ⟨(1446,1450),[29]⟩,
  ⟨(1449,1452),[3, 7]⟩,
  ⟨(1577,1580),[6]⟩,
  ⟨(1579,1582),[50]⟩,
  ⟨(1585,1590),[13]⟩,
  ⟨(1588,1592),[18]⟩,
  ⟨(1590,1594),[40]⟩,
  ⟨(1593,1596),[44]⟩,
  ⟨(1742,1748),[2]⟩,
  ⟨(1744,1750),[43]⟩,
  ⟨(1758,1764),[11]⟩,
  ⟨(1761,1766),[16]⟩,
  ⟨(1766,1770),[5]⟩,
  ⟨(1771,1774),[36]⟩,
  ⟨(1891,1896),[19]⟩,
  ⟨(1894,1898),[8]⟩,
  ⟨(1907,1912),[31]⟩,
  ⟨(1910,1914),[56]⟩,
  ⟨(2373,2382),[17]⟩,
  ⟨(2376,2384),[14]⟩,
  ⟨(2378,2386),[53]⟩,
  ⟨(2381,2388),[23, 30]⟩,
  ⟨(2384,2390),[4]⟩,
  ⟨(2397,2404),[41]⟩,
  ⟨(2400,2406),[9, 46]⟩,
  ⟨(2403,2408),[22]⟩,
  ⟨(2405,2410),[33]⟩,
  ⟨(2408,2412),[51]⟩,
  ⟨(2530,2536),[48]⟩,
  ⟨(2533,2538),[39]⟩,
  ⟨(2539,2546),[27]⟩,
  ⟨(2690,2700),[26]⟩,
  ⟨(2693,2702),[12]⟩,
  ⟨(2695,2704),[45, 55]⟩,
  ⟨(2698,2706),[21, 32, 42]⟩,
  ⟨(2701,2708),[10]⟩,
  ⟨(2703,2710),[47]⟩,
  ⟨(2706,2712),[37]⟩,
  ⟨(2712,2720),[28]⟩,
  ⟨(2717,2724),[54]⟩,
  ⟨(2720,2726),[20, 24]⟩,
  ⟨(2722,2728),[35, 38]⟩,
  ⟨(2725,2730),[49, 52]⟩,
  ⟨(2842,2850),[25]⟩,
  ⟨(2850,2856),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R493
