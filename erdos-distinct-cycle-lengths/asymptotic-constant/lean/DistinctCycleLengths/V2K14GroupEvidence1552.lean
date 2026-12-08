module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1552
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(236, 299), (249, 246), (237, 297), (314, 314), (312, 315), (316, 253), (307, 248), (309, 312), (313, 319), (318, 316), (314, 316), (310, 312), (320, 313), (313, 310), (311, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1410,1538),[15]⟩,
  ⟨(1413,1418),[0]⟩,
  ⟨(1417,1418),[1]⟩,
  ⟨(1418,1543),[3]⟩,
  ⟨(1425,1427),[7]⟩,
  ⟨(1428,1433),[29]⟩,
  ⟨(1436,1566),[13]⟩,
  ⟨(1448,1566),[44]⟩,
  ⟨(1564,1570),[18]⟩,
  ⟨(1564,1575),[50]⟩,
  ⟨(1566,1569),[6]⟩,
  ⟨(1570,1574),[40]⟩,
  ⟨(1718,1848),[2]⟩,
  ⟨(1728,1857),[36]⟩,
  ⟨(1731,1738),[16]⟩,
  ⟨(1733,1739),[5]⟩,
  ⟨(1738,1743),[11]⟩,
  ⟨(1740,1743),[43]⟩,
  ⟨(1756,1880),[31]⟩,
  ⟨(1759,1866),[8]⟩,
  ⟨(1882,1886),[56]⟩,
  ⟨(1882,1889),[19]⟩,
  ⟨(2344,2353),[9]⟩,
  ⟨(2348,2354),[30]⟩,
  ⟨(2355,2358),[17]⟩,
  ⟨(2356,2480),[53]⟩,
  ⟨(2357,2367),[4]⟩,
  ⟨(2358,2365),[14]⟩,
  ⟨(2358,2367),[41]⟩,
  ⟨(2358,2483),[22]⟩,
  ⟨(2359,2369),[51]⟩,
  ⟨(2361,2371),[23]⟩,
  ⟨(2369,2370),[46]⟩,
  ⟨(2373,2379),[33]⟩,
  ⟨(2386,2504),[27]⟩,
  ⟨(2387,2510),[48]⟩,
  ⟨(2500,2513),[39]⟩,
  ⟨(2658,2664),[12]⟩,
  ⟨(2658,2673),[24]⟩,
  ⟨(2662,2666),[45]⟩,
  ⟨(2664,2799),[52]⟩,
  ⟨(2667,2681),[37]⟩,
  ⟨(2668,2788),[42]⟩,
  ⟨(2669,2674),[35]⟩,
  ⟨(2669,2681),[10]⟩,
  ⟨(2670,2677),[55]⟩,
  ⟨(2673,2677),[38]⟩,
  ⟨(2675,2677),[21]⟩,
  ⟨(2677,2680),[54]⟩,
  ⟨(2677,2683),[20]⟩,
  ⟨(2678,2679),[32]⟩,
  ⟨(2678,2681),[26]⟩,
  ⟨(2678,2683),[28]⟩,
  ⟨(2685,2691),[49]⟩,
  ⟨(2687,2689),[47]⟩,
  ⟨(2699,2808),[25]⟩,
  ⟨(2705,2820),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1552
