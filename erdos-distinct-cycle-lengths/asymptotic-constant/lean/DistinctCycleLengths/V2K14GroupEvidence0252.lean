module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R252
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(245, 276), (245, 246), (245, 276), (315, 316), (315, 316), (315, 285), (315, 285), (307, 309), (313, 312), (314, 313), (315, 316), (315, 316), (315, 316), (315, 316), (315, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1427,1431),[0]⟩,
  ⟨(1427,1493),[15]⟩,
  ⟨(1433,1435),[7]⟩,
  ⟨(1433,1496),[3]⟩,
  ⟨(1434,1436),[29]⟩,
  ⟨(1435,1439),[1]⟩,
  ⟨(1514,1574),[44]⟩,
  ⟨(1518,1575),[13]⟩,
  ⟨(1564,1566),[50]⟩,
  ⟨(1565,1568),[6]⟩,
  ⟨(1574,1577),[40]⟩,
  ⟨(1575,1579),[18]⟩,
  ⟨(1741,1745),[43]⟩,
  ⟨(1742,1808),[2]⟩,
  ⟨(1747,1809),[36]⟩,
  ⟨(1748,1751),[5]⟩,
  ⟨(1750,1754),[16]⟩,
  ⟨(1750,1755),[11]⟩,
  ⟨(1822,1880),[8]⟩,
  ⟨(1831,1889),[31]⟩,
  ⟨(1880,1885),[19]⟩,
  ⟨(1889,1892),[56]⟩,
  ⟨(2370,2375),[4]⟩,
  ⟨(2370,2376),[23]⟩,
  ⟨(2371,2375),[30]⟩,
  ⟨(2371,2438),[53]⟩,
  ⟨(2372,2379),[14]⟩,
  ⟨(2372,2380),[17]⟩,
  ⟨(2377,2379),[51]⟩,
  ⟨(2377,2380),[33]⟩,
  ⟨(2378,2382),[9]⟩,
  ⟨(2378,2443),[22]⟩,
  ⟨(2379,2383),[46]⟩,
  ⟨(2379,2384),[41]⟩,
  ⟨(2452,2509),[48]⟩,
  ⟨(2465,2520),[27]⟩,
  ⟨(2509,2513),[39]⟩,
  ⟨(2684,2688),[37]⟩,
  ⟨(2684,2689),[47]⟩,
  ⟨(2685,2691),[10]⟩,
  ⟨(2685,2692),[21]⟩,
  ⟨(2686,2692),[32, 45]⟩,
  ⟨(2686,2693),[55]⟩,
  ⟨(2686,2753),[42]⟩,
  ⟨(2687,2694),[12]⟩,
  ⟨(2687,2696),[26]⟩,
  ⟨(2692,2695),[35, 49]⟩,
  ⟨(2692,2696),[38]⟩,
  ⟨(2692,2756),[52]⟩,
  ⟨(2693,2697),[24]⟩,
  ⟨(2693,2698),[20]⟩,
  ⟨(2694,2699),[54]⟩,
  ⟨(2695,2702),[28]⟩,
  ⟨(2767,2824),[34]⟩,
  ⟨(2771,2825),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R252
