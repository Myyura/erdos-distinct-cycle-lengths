module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R492
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(251, 283), (244, 245), (251, 283), (316, 317), (316, 317), (308, 278), (308, 278), (293, 297), (327, 325), (323, 322), (316, 317), (316, 317), (316, 317), (316, 317), (320, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1416,1423),[0]⟩,
  ⟨(1427,1497),[15]⟩,
  ⟨(1435,1440),[1]⟩,
  ⟨(1442,1445),[29]⟩,
  ⟨(1446,1448),[7]⟩,
  ⟨(1461,1525),[3]⟩,
  ⟨(1507,1564),[13]⟩,
  ⟨(1515,1575),[44]⟩,
  ⟨(1572,1576),[6]⟩,
  ⟨(1575,1578),[50]⟩,
  ⟨(1584,1588),[18]⟩,
  ⟨(1587,1590),[40]⟩,
  ⟨(1735,1742),[43]⟩,
  ⟨(1747,1817),[2]⟩,
  ⟨(1751,1757),[11]⟩,
  ⟨(1755,1760),[16]⟩,
  ⟨(1762,1765),[5]⟩,
  ⟨(1784,1847),[36]⟩,
  ⟨(1815,1872),[8]⟩,
  ⟨(1829,1887),[31]⟩,
  ⟨(1884,1890),[19]⟩,
  ⟨(1907,1910),[56]⟩,
  ⟨(2360,2371),[17]⟩,
  ⟨(2364,2374),[14]⟩,
  ⟨(2370,2378),[30]⟩,
  ⟨(2371,2379),[23]⟩,
  ⟨(2375,2382),[4]⟩,
  ⟨(2382,2453),[53]⟩,
  ⟨(2390,2396),[41]⟩,
  ⟨(2393,2398),[9]⟩,
  ⟨(2394,2399),[46]⟩,
  ⟨(2401,2404),[33]⟩,
  ⟨(2405,2407),[51]⟩,
  ⟨(2413,2479),[22]⟩,
  ⟨(2451,2507),[48]⟩,
  ⟨(2461,2516),[27]⟩,
  ⟨(2527,2532),[39]⟩,
  ⟨(2676,2688),[26]⟩,
  ⟨(2679,2690),[12]⟩,
  ⟨(2682,2692),[45]⟩,
  ⟨(2683,2693),[55]⟩,
  ⟨(2687,2696),[21, 32]⟩,
  ⟨(2691,2699),[10]⟩,
  ⟨(2694,2701),[47]⟩,
  ⟨(2698,2704),[37]⟩,
  ⟨(2702,2773),[42]⟩,
  ⟨(2703,2711),[28]⟩,
  ⟨(2710,2716),[54]⟩,
  ⟨(2713,2718),[24]⟩,
  ⟨(2714,2719),[20]⟩,
  ⟨(2716,2720),[35]⟩,
  ⟨(2717,2721),[38]⟩,
  ⟨(2721,2724),[49]⟩,
  ⟨(2736,2801),[52]⟩,
  ⟨(2763,2816),[25]⟩,
  ⟨(2771,2827),[34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R492
