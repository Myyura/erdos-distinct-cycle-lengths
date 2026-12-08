module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1389
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 277), (307, 277), (247, 247), (316, 317), (316, 317), (316, 317), (316, 317), (249, 282), (249, 279), (313, 312), (316, 317), (316, 317), (316, 317), (316, 317), (315, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1434,1438),[0]⟩,
  ⟨(1435,1437),[3, 7]⟩,
  ⟨(1435,1440),[15]⟩,
  ⟨(1443,1507),[50]⟩,
  ⟨(1445,1510),[6]⟩,
  ⟨(1500,1559),[29]⟩,
  ⟨(1505,1562),[1]⟩,
  ⟨(1576,1578),[44]⟩,
  ⟨(1577,1580),[40]⟩,
  ⟨(1579,1583),[18]⟩,
  ⟨(1580,1585),[13]⟩,
  ⟨(1748,1749),[36]⟩,
  ⟨(1748,1752),[43]⟩,
  ⟨(1750,1755),[2]⟩,
  ⟨(1751,1754),[5]⟩,
  ⟨(1761,1827),[8]⟩,
  ⟨(1762,1829),[19]⟩,
  ⟨(1820,1877),[16]⟩,
  ⟨(1822,1878),[11]⟩,
  ⟨(1892,1895),[56]⟩,
  ⟨(1893,1897),[31]⟩,
  ⟨(2375,2381),[4]⟩,
  ⟨(2376,2383),[23]⟩,
  ⟨(2379,2381),[51]⟩,
  ⟨(2379,2384),[30]⟩,
  ⟨(2380,2383),[33]⟩,
  ⟨(2380,2386),[53]⟩,
  ⟨(2382,2386),[22]⟩,
  ⟨(2382,2389),[14]⟩,
  ⟨(2383,2388),[9]⟩,
  ⟨(2383,2391),[17]⟩,
  ⟨(2390,2456),[39]⟩,
  ⟨(2391,2458),[48]⟩,
  ⟨(2449,2506),[46]⟩,
  ⟨(2451,2507),[41]⟩,
  ⟨(2527,2534),[27]⟩,
  ⟨(2688,2693),[37]⟩,
  ⟨(2689,2695),[47]⟩,
  ⟨(2691,2698),[10]⟩,
  ⟨(2692,2700),[21]⟩,
  ⟨(2695,2698),[49, 52]⟩,
  ⟨(2695,2701),[32, 42]⟩,
  ⟨(2696,2700),[35, 38]⟩,
  ⟨(2696,2703),[45, 55]⟩,
  ⟨(2698,2703),[20, 24]⟩,
  ⟨(2698,2706),[12]⟩,
  ⟨(2699,2708),[26]⟩,
  ⟨(2706,2773),[34]⟩,
  ⟨(2710,2780),[25]⟩,
  ⟨(2766,2822),[54]⟩,
  ⟨(2771,2825),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1389
