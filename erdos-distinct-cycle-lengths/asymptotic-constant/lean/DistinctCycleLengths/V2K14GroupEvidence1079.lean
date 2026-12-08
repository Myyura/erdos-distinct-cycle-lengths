module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1079
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 239), (238, 235), (243, 292), (292, 317), (316, 317), (328, 317), (316, 317), (328, 305), (304, 307), (316, 317), (340, 317), (316, 317), (316, 317), (292, 317), (316, 317)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1410,1425),[1]⟩,
  ⟨(1422,1425),[29]⟩,
  ⟨(1427,1472),[3]⟩,
  ⟨(1429,1468),[7]⟩,
  ⟨(1441,1466),[0]⟩,
  ⟨(1451,1470),[15]⟩,
  ⟨(1556,1563),[6]⟩,
  ⟨(1556,1585),[18, 40]⟩,
  ⟨(1563,1604),[50]⟩,
  ⟨(1568,1585),[13]⟩,
  ⟨(1585,1616),[44]⟩,
  ⟨(1709,1785),[5]⟩,
  ⟨(1719,1789),[36]⟩,
  ⟨(1742,1750),[16]⟩,
  ⟨(1742,1762),[11]⟩,
  ⟨(1743,1787),[2]⟩,
  ⟨(1783,1793),[43]⟩,
  ⟨(1860,1902),[31]⟩,
  ⟨(1880,1896),[19]⟩,
  ⟨(1880,1908),[8]⟩,
  ⟨(1896,1902),[56]⟩,
  ⟨(2334,2376),[41]⟩,
  ⟨(2351,2423),[22]⟩,
  ⟨(2353,2419),[33]⟩,
  ⟨(2354,2382),[4]⟩,
  ⟨(2354,2394),[23]⟩,
  ⟨(2363,2423),[9]⟩,
  ⟨(2365,2417),[17]⟩,
  ⟨(2376,2394),[46]⟩,
  ⟨(2377,2417),[14]⟩,
  ⟨(2387,2421),[30]⟩,
  ⟨(2389,2419),[51]⟩,
  ⟨(2421,2423),[53]⟩,
  ⟨(2480,2514),[39]⟩,
  ⟨(2514,2540),[48]⟩,
  ⟨(2536,2540),[27]⟩,
  ⟨(2633,2736),[38]⟩,
  ⟨(2655,2740),[35]⟩,
  ⟨(2667,2738),[42]⟩,
  ⟨(2669,2734),[32]⟩,
  ⟨(2671,2674),[21, 37]⟩,
  ⟨(2671,2686),[10]⟩,
  ⟨(2671,2734),[47]⟩,
  ⟨(2681,2736),[20]⟩,
  ⟨(2686,2693),[28]⟩,
  ⟨(2691,2740),[52]⟩,
  ⟨(2693,2722),[54]⟩,
  ⟨(2693,2736),[49]⟩,
  ⟨(2703,2740),[24]⟩,
  ⟨(2705,2734),[55]⟩,
  ⟨(2717,2734),[26]⟩,
  ⟨(2727,2738),[12, 45]⟩,
  ⟨(2831,2832),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1079
