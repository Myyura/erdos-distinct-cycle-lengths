module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R49
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(387, 388), (291, 292), (307, 308), (291, 292), (303, 292), (291, 292), (303, 292), (301, 304), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1460,1467),[13, 18, 40, 44]⟩,
  ⟨(1465,1472),[6, 50]⟩,
  ⟨(1471,1476),[7]⟩,
  ⟨(1488,1493),[0]⟩,
  ⟨(1551,1556),[29]⟩,
  ⟨(1556,1575),[1]⟩,
  ⟨(1572,1579),[3]⟩,
  ⟨(1577,1584),[15]⟩,
  ⟨(1746,1752),[56]⟩,
  ⟨(1752,1770),[31]⟩,
  ⟨(1764,1768),[8, 19]⟩,
  ⟨(1768,1774),[5]⟩,
  ⟨(1772,1780),[43]⟩,
  ⟨(1848,1854),[11, 16]⟩,
  ⟨(1858,1864),[36]⟩,
  ⟨(1876,1880),[2]⟩,
  ⟨(2336,2352),[27]⟩,
  ⟨(2348,2350),[39, 48]⟩,
  ⟨(2352,2356),[33, 51]⟩,
  ⟨(2354,2364),[14]⟩,
  ⟨(2364,2378),[17]⟩,
  ⟨(2432,2436),[41, 46]⟩,
  ⟨(2434,2444),[23]⟩,
  ⟨(2440,2448),[22]⟩,
  ⟨(2444,2458),[4]⟩,
  ⟨(2448,2464),[9]⟩,
  ⟨(2460,2462),[30, 53]⟩,
  ⟨(2635,2644),[49]⟩,
  ⟨(2640,2653),[25, 34]⟩,
  ⟨(2644,2659),[20, 38]⟩,
  ⟨(2656,2657),[26, 32, 55]⟩,
  ⟨(2715,2724),[28]⟩,
  ⟨(2724,2739),[54]⟩,
  ⟨(2736,2737),[10, 21, 37, 47]⟩,
  ⟨(2740,2743),[24, 35, 52]⟩,
  ⟨(2741,2752),[42]⟩,
  ⟨(2752,2765),[12, 45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R49
