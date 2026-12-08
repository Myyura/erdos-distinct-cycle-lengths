module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1309
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(392, 392), (294, 295), (311, 311), (294, 295), (314, 309), (294, 295), (314, 309), (303, 305), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1479,1485),[6, 50]⟩,
  ⟨(1487,1491),[7]⟩,
  ⟨(1489,1490),[13, 18, 40, 44]⟩,
  ⟨(1515,1516),[0]⟩,
  ⟨(1568,1572),[29]⟩,
  ⟨(1594,1598),[15]⟩,
  ⟨(1600,1608),[1]⟩,
  ⟨(1602,1605),[3]⟩,
  ⟨(1764,1770),[56]⟩,
  ⟨(1790,1796),[43]⟩,
  ⟨(1793,1794),[8, 19]⟩,
  ⟨(1798,1804),[31]⟩,
  ⟨(1800,1801),[5]⟩,
  ⟨(1879,1883),[36]⟩,
  ⟨(1881,1882),[11, 16]⟩,
  ⟨(1907,1908),[2]⟩,
  ⟨(2378,2386),[14]⟩,
  ⟨(2381,2384),[39, 48]⟩,
  ⟨(2388,2392),[27]⟩,
  ⟨(2389,2390),[33, 51]⟩,
  ⟨(2414,2418),[17]⟩,
  ⟨(2459,2467),[23]⟩,
  ⟨(2467,2473),[22]⟩,
  ⟨(2470,2471),[41, 46]⟩,
  ⟨(2495,2499),[4]⟩,
  ⟨(2496,2497),[30, 53]⟩,
  ⟨(2501,2507),[9]⟩,
  ⟨(2663,2671),[49]⟩,
  ⟨(2692,2695),[26, 32, 55]⟩,
  ⟨(2693,2695),[25, 34]⟩,
  ⟨(2699,2703),[20, 38]⟩,
  ⟨(2744,2752),[28]⟩,
  ⟨(2770,2778),[42]⟩,
  ⟨(2773,2776),[10, 21, 37, 47]⟩,
  ⟨(2780,2784),[54]⟩,
  ⟨(2781,2782),[24, 35, 52]⟩,
  ⟨(2806,2810),[12, 45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1309
