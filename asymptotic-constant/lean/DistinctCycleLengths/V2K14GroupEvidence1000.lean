module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1000
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(240, 326), (240, 250), (281, 352), (302, 304), (302, 304), (322, 263), (336, 229), (312, 314), (312, 314), (312, 314), (336, 338), (312, 314), (307, 307), (312, 314), (312, 314)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1416,1457),[29]⟩,
  ⟨(1423,1430),[1]⟩,
  ⟨(1427,1589),[13]⟩,
  ⟨(1442,1603),[3]⟩,
  ⟨(1458,1618),[44]⟩,
  ⟨(1459,1481),[0]⟩,
  ⟨(1467,1493),[7]⟩,
  ⟨(1471,1634),[15]⟩,
  ⟨(1535,1543),[40]⟩,
  ⟨(1555,1563),[6]⟩,
  ⟨(1564,1574),[18]⟩,
  ⟨(1584,1594),[50]⟩,
  ⟨(1723,1764),[11]⟩,
  ⟨(1728,1886),[31]⟩,
  ⟨(1748,1906),[8]⟩,
  ⟨(1759,1924),[2, 36]⟩,
  ⟨(1761,1766),[16]⟩,
  ⟨(1766,1788),[5]⟩,
  ⟨(1803,1831),[43]⟩,
  ⟨(1871,1881),[19]⟩,
  ⟨(1891,1901),[56]⟩,
  ⟨(2358,2361),[4, 41]⟩,
  ⟨(2373,2529),[27]⟩,
  ⟨(2376,2423),[23, 46]⟩,
  ⟨(2378,2408),[33]⟩,
  ⟨(2393,2549),[48]⟩,
  ⟨(2398,2428),[14]⟩,
  ⟨(2402,2569),[22, 53]⟩,
  ⟨(2405,2421),[17]⟩,
  ⟨(2416,2417),[9, 30]⟩,
  ⟨(2425,2441),[51]⟩,
  ⟨(2476,2492),[39]⟩,
  ⟨(2663,2817),[34]⟩,
  ⟨(2664,2713),[10]⟩,
  ⟨(2678,2679),[37]⟩,
  ⟨(2683,2730),[28, 47]⟩,
  ⟨(2690,2859),[42]⟩,
  ⟨(2694,2846),[25]⟩,
  ⟨(2695,2709),[38]⟩,
  ⟨(2695,2729),[32]⟩,
  ⟨(2696,2697),[21, 54]⟩,
  ⟨(2712,2728),[20]⟩,
  ⟨(2714,2746),[26]⟩,
  ⟨(2719,2890),[52]⟩,
  ⟨(2723,2724),[12, 35]⟩,
  ⟨(2732,2748),[55]⟩,
  ⟨(2734,2766),[49]⟩,
  ⟨(2753,2754),[24, 45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1000
