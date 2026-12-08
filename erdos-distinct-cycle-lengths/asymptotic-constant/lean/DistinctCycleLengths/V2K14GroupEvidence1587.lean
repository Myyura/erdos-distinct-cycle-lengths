module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1587
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 245), (303, 306), (305, 304), (301, 303), (256, 254), (314, 316), (318, 317), (314, 317), (317, 317), (316, 314), (316, 318), (315, 317), (314, 317), (316, 316), (318, 318)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1434,1437),[3]⟩,
  ⟨(1435,1438),[1]⟩,
  ⟨(1476,1484),[29]⟩,
  ⟨(1478,1487),[15]⟩,
  ⟨(1502,1505),[40]⟩,
  ⟨(1507,1509),[18]⟩,
  ⟨(1554,1560),[7]⟩,
  ⟨(1558,1562),[0]⟩,
  ⟨(1577,1583),[13]⟩,
  ⟨(1578,1583),[50]⟩,
  ⟨(1579,1585),[6]⟩,
  ⟨(1582,1583),[44]⟩,
  ⟨(1744,1755),[11]⟩,
  ⟨(1751,1754),[2]⟩,
  ⟨(1796,1800),[36]⟩,
  ⟨(1798,1807),[16]⟩,
  ⟨(1818,1826),[19]⟩,
  ⟨(1820,1821),[31]⟩,
  ⟨(1868,1875),[43]⟩,
  ⟨(1873,1877),[5]⟩,
  ⟨(1895,1900),[56]⟩,
  ⟨(1896,1902),[8]⟩,
  ⟨(2378,2386),[53]⟩,
  ⟨(2381,2387),[46]⟩,
  ⟨(2382,2391),[4]⟩,
  ⟨(2383,2386),[9]⟩,
  ⟨(2422,2439),[23]⟩,
  ⟨(2425,2435),[41]⟩,
  ⟨(2426,2431),[33]⟩,
  ⟨(2428,2434),[30]⟩,
  ⟨(2429,2435),[17]⟩,
  ⟨(2429,2438),[22]⟩,
  ⟨(2452,2460),[27]⟩,
  ⟨(2453,2456),[39]⟩,
  ⟨(2499,2511),[14]⟩,
  ⟨(2508,2511),[51]⟩,
  ⟨(2525,2532),[48]⟩,
  ⟨(2692,2704),[47]⟩,
  ⟨(2695,2706),[10]⟩,
  ⟨(2696,2705),[12]⟩,
  ⟨(2697,2701),[45]⟩,
  ⟨(2698,2706),[54]⟩,
  ⟨(2701,2703),[52]⟩,
  ⟨(2738,2752),[26]⟩,
  ⟨(2739,2756),[28]⟩,
  ⟨(2741,2751),[42]⟩,
  ⟨(2741,2756),[21]⟩,
  ⟨(2743,2748),[32]⟩,
  ⟨(2743,2749),[35]⟩,
  ⟨(2744,2754),[37]⟩,
  ⟨(2746,2755),[24]⟩,
  ⟨(2747,2748),[38]⟩,
  ⟨(2748,2754),[20]⟩,
  ⟨(2767,2775),[25]⟩,
  ⟨(2768,2773),[34]⟩,
  ⟨(2817,2826),[55]⟩,
  ⟨(2819,2826),[49]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1587
