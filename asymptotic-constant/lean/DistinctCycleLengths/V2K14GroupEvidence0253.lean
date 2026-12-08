module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R253
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 292), (307, 292), (247, 247), (316, 317), (316, 317), (316, 317), (316, 317), (249, 265), (249, 264), (313, 312), (316, 317), (316, 317), (316, 317), (316, 317), (315, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1434,1436),[0]⟩,
  ⟨(1435,1437),[3, 7]⟩,
  ⟨(1435,1438),[15]⟩,
  ⟨(1443,1475),[50]⟩,
  ⟨(1445,1478),[6]⟩,
  ⟨(1530,1559),[29]⟩,
  ⟨(1535,1562),[1]⟩,
  ⟨(1576,1578),[44]⟩,
  ⟨(1577,1580),[40]⟩,
  ⟨(1579,1583),[18]⟩,
  ⟨(1580,1585),[13]⟩,
  ⟨(1748,1749),[36]⟩,
  ⟨(1748,1750),[43]⟩,
  ⟨(1750,1753),[2]⟩,
  ⟨(1751,1754),[5]⟩,
  ⟨(1761,1795),[8]⟩,
  ⟨(1762,1797),[19]⟩,
  ⟨(1850,1877),[16]⟩,
  ⟨(1852,1878),[11]⟩,
  ⟨(1892,1895),[56]⟩,
  ⟨(1893,1897),[31]⟩,
  ⟨(2375,2379),[4]⟩,
  ⟨(2376,2381),[23]⟩,
  ⟨(2379,2381),[51]⟩,
  ⟨(2379,2382),[30]⟩,
  ⟨(2380,2383),[33]⟩,
  ⟨(2380,2384),[53]⟩,
  ⟨(2382,2386),[22]⟩,
  ⟨(2382,2387),[14]⟩,
  ⟨(2383,2388),[9]⟩,
  ⟨(2383,2389),[17]⟩,
  ⟨(2390,2424),[39]⟩,
  ⟨(2391,2426),[48]⟩,
  ⟨(2479,2506),[46]⟩,
  ⟨(2481,2507),[41]⟩,
  ⟨(2527,2534),[27]⟩,
  ⟨(2688,2691),[37]⟩,
  ⟨(2689,2693),[47]⟩,
  ⟨(2691,2696),[10]⟩,
  ⟨(2692,2698),[21]⟩,
  ⟨(2695,2698),[49, 52]⟩,
  ⟨(2695,2699),[32, 42]⟩,
  ⟨(2696,2700),[35, 38]⟩,
  ⟨(2696,2701),[45, 55]⟩,
  ⟨(2698,2703),[20, 24]⟩,
  ⟨(2698,2704),[12]⟩,
  ⟨(2699,2706),[26]⟩,
  ⟨(2706,2741),[34]⟩,
  ⟨(2710,2748),[25]⟩,
  ⟨(2796,2822),[54]⟩,
  ⟨(2801,2825),[28]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R253
