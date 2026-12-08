module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1078
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(248, 239), (236, 235), (240, 294), (292, 317), (316, 317), (328, 317), (316, 317), (328, 305), (304, 307), (316, 317), (339, 318), (316, 317), (316, 317), (292, 317), (316, 317)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1408,1425),[1]⟩,
  ⟨(1420,1425),[29]⟩,
  ⟨(1424,1470),[7]⟩,
  ⟨(1424,1474),[3]⟩,
  ⟨(1436,1468),[0]⟩,
  ⟨(1447,1473),[15]⟩,
  ⟨(1555,1586),[18]⟩,
  ⟨(1556,1563),[6]⟩,
  ⟨(1556,1585),[40]⟩,
  ⟨(1564,1603),[50]⟩,
  ⟨(1568,1585),[13]⟩,
  ⟨(1586,1615),[44]⟩,
  ⟨(1704,1787),[5]⟩,
  ⟨(1716,1791),[36]⟩,
  ⟨(1740,1789),[2]⟩,
  ⟨(1742,1760),[11]⟩,
  ⟨(1743,1747),[16]⟩,
  ⟨(1786,1787),[43]⟩,
  ⟨(1860,1902),[31]⟩,
  ⟨(1880,1908),[8]⟩,
  ⟨(1881,1895),[19]⟩,
  ⟨(1895,1903),[56]⟩,
  ⟨(2332,2376),[41]⟩,
  ⟨(2347,2426),[22]⟩,
  ⟨(2348,2421),[33]⟩,
  ⟨(2354,2380),[4]⟩,
  ⟨(2355,2391),[23]⟩,
  ⟨(2359,2420),[17]⟩,
  ⟨(2360,2425),[9]⟩,
  ⟨(2372,2419),[14]⟩,
  ⟨(2377,2391),[46]⟩,
  ⟨(2383,2422),[51]⟩,
  ⟨(2384,2423),[30]⟩,
  ⟨(2419,2424),[53]⟩,
  ⟨(2480,2514),[39]⟩,
  ⟨(2515,2539),[48]⟩,
  ⟨(2537,2539),[27]⟩,
  ⟨(2628,2738),[38]⟩,
  ⟨(2652,2742),[35]⟩,
  ⟨(2664,2736),[32]⟩,
  ⟨(2664,2740),[42]⟩,
  ⟨(2671,2672),[21, 37]⟩,
  ⟨(2671,2684),[10]⟩,
  ⟨(2672,2731),[47]⟩,
  ⟨(2675,2739),[20]⟩,
  ⟨(2683,2694),[28]⟩,
  ⟨(2687,2739),[49]⟩,
  ⟨(2687,2743),[52]⟩,
  ⟨(2694,2719),[54]⟩,
  ⟨(2699,2737),[55]⟩,
  ⟨(2699,2743),[24]⟩,
  ⟨(2711,2737),[26]⟩,
  ⟨(2723,2741),[45]⟩,
  ⟨(2724,2740),[12]⟩,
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1078
