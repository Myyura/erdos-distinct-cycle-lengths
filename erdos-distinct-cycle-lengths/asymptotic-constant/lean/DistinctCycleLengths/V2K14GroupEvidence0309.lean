module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R309
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 263), (248, 248), (308, 263), (306, 306), (302, 302), (255, 303), (258, 306), (315, 317), (309, 307), (312, 311), (317, 318), (317, 318), (317, 318), (317, 318), (283, 283)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1412,1417),[0]⟩,
  ⟨(1425,1521),[44]⟩,
  ⟨(1429,1431),[29]⟩,
  ⟨(1433,1437),[1]⟩,
  ⟨(1437,1439),[7]⟩,
  ⟨(1453,1544),[3]⟩,
  ⟨(1464,1563),[13]⟩,
  ⟨(1467,1554),[15]⟩,
  ⟨(1525,1527),[18]⟩,
  ⟨(1541,1543),[6]⟩,
  ⟨(1554,1555),[40]⟩,
  ⟨(1570,1571),[50]⟩,
  ⟨(1720,1724),[16]⟩,
  ⟨(1737,1834),[8]⟩,
  ⟨(1746,1833),[2]⟩,
  ⟨(1747,1752),[11]⟩,
  ⟨(1750,1846),[31]⟩,
  ⟨(1755,1760),[43]⟩,
  ⟨(1757,1760),[5]⟩,
  ⟨(1768,1860),[36]⟩,
  ⟨(1863,1866),[56]⟩,
  ⟨(1866,1868),[19]⟩,
  ⟨(2340,2344),[4]⟩,
  ⟨(2342,2346),[46]⟩,
  ⟨(2345,2352),[30]⟩,
  ⟨(2352,2354),[51]⟩,
  ⟨(2355,2454),[27]⟩,
  ⟨(2357,2358),[33]⟩,
  ⟨(2360,2368),[14]⟩,
  ⟨(2371,2378),[17]⟩,
  ⟨(2374,2380),[9]⟩,
  ⟨(2375,2380),[23]⟩,
  ⟨(2376,2465),[22]⟩,
  ⟨(2383,2388),[41]⟩,
  ⟨(2400,2498),[48]⟩,
  ⟨(2410,2496),[53]⟩,
  ⟨(2461,2462),[39]⟩,
  ⟨(2646,2651),[32]⟩,
  ⟨(2648,2651),[20]⟩,
  ⟨(2654,2659),[10]⟩,
  ⟨(2656,2659),[37]⟩,
  ⟨(2657,2753),[34]⟩,
  ⟨(2661,2667),[24]⟩,
  ⟨(2662,2667),[54]⟩,
  ⟨(2663,2673),[12]⟩,
  ⟨(2666,2669),[49]⟩,
  ⟨(2668,2675),[28]⟩,
  ⟨(2677,2679),[38]⟩,
  ⟨(2683,2687),[47]⟩,
  ⟨(2683,2773),[52]⟩,
  ⟨(2685,2693),[26]⟩,
  ⟨(2690,2695),[35]⟩,
  ⟨(2692,2701),[45]⟩,
  ⟨(2695,2701),[21]⟩,
  ⟨(2696,2795),[25]⟩,
  ⟨(2697,2783),[42]⟩,
  ⟨(2709,2717),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R309
