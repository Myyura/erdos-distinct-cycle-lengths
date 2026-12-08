module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R254
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 244), (303, 244), (244, 244), (312, 313), (312, 313), (312, 313), (312, 313), (248, 313), (243, 302), (307, 306), (312, 313), (312, 313), (312, 313), (312, 313), (310, 310)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1414,1416),[3, 7]⟩,
  ⟨(1417,1424),[0]⟩,
  ⟨(1419,1427),[15]⟩,
  ⟨(1420,1537),[29]⟩,
  ⟨(1422,1547),[50]⟩,
  ⟨(1425,1551),[6]⟩,
  ⟨(1427,1542),[1]⟩,
  ⟨(1553,1555),[44]⟩,
  ⟨(1555,1558),[40]⟩,
  ⟨(1558,1562),[18]⟩,
  ⟨(1560,1565),[13]⟩,
  ⟨(1721,1722),[36]⟩,
  ⟨(1726,1729),[5]⟩,
  ⟨(1726,1733),[43]⟩,
  ⟨(1729,1737),[2]⟩,
  ⟨(1737,1852),[16]⟩,
  ⟨(1737,1864),[8]⟩,
  ⟨(1739,1867),[19]⟩,
  ⟨(1740,1854),[11]⟩,
  ⟨(1865,1868),[56]⟩,
  ⟨(1867,1871),[31]⟩,
  ⟨(2343,2345),[51]⟩,
  ⟨(2343,2352),[4]⟩,
  ⟨(2345,2348),[33]⟩,
  ⟨(2345,2355),[23]⟩,
  ⟨(2348,2352),[22]⟩,
  ⟨(2348,2356),[30]⟩,
  ⟨(2350,2355),[9]⟩,
  ⟨(2350,2359),[53]⟩,
  ⟨(2353,2363),[14]⟩,
  ⟨(2355,2366),[17]⟩,
  ⟨(2356,2471),[46]⟩,
  ⟨(2356,2483),[39]⟩,
  ⟨(2358,2486),[48]⟩,
  ⟨(2359,2473),[41]⟩,
  ⟨(2494,2501),[27]⟩,
  ⟨(2650,2658),[37]⟩,
  ⟨(2652,2661),[47]⟩,
  ⟨(2655,2658),[49, 52]⟩,
  ⟨(2655,2665),[10]⟩,
  ⟨(2657,2661),[35, 38]⟩,
  ⟨(2657,2668),[21]⟩,
  ⟨(2660,2665),[20, 24]⟩,
  ⟨(2660,2669),[32, 42]⟩,
  ⟨(2662,2672),[45, 55]⟩,
  ⟨(2665,2676),[12]⟩,
  ⟨(2667,2679),[26]⟩,
  ⟨(2668,2796),[34]⟩,
  ⟨(2669,2783),[54]⟩,
  ⟨(2675,2806),[25]⟩,
  ⟨(2676,2788),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R254
