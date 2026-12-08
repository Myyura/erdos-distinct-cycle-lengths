module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1375
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(243, 244), (302, 327), (302, 279), (241, 266), (301, 266), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (338, 327), (314, 315), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1414,1419),[15]⟩,
  ⟨(1414,1467),[29]⟩,
  ⟨(1419,1474),[3]⟩,
  ⟨(1467,1474),[1]⟩,
  ⟨(1477,1484),[18]⟩,
  ⟨(1489,1508),[40]⟩,
  ⟨(1546,1551),[0]⟩,
  ⟨(1563,1570),[7]⟩,
  ⟨(1570,1575),[6, 44]⟩,
  ⟨(1587,1594),[13, 50]⟩,
  ⟨(1728,1782),[16]⟩,
  ⟨(1734,1788),[2]⟩,
  ⟨(1746,1752),[36]⟩,
  ⟨(1792,1798),[19, 31]⟩,
  ⟨(1794,1812),[11]⟩,
  ⟨(1860,1866),[5, 43]⟩,
  ⟨(1902,1908),[8, 56]⟩,
  ⟨(2356,2364),[22, 30]⟩,
  ⟨(2376,2440),[9, 53]⟩,
  ⟨(2380,2424),[23, 41]⟩,
  ⟨(2398,2402),[17, 33]⟩,
  ⟨(2412,2416),[4, 46]⟩,
  ⟨(2434,2450),[27, 39]⟩,
  ⟨(2508,2512),[14, 51]⟩,
  ⟨(2512,2520),[48]⟩,
  ⟨(2670,2679),[35]⟩,
  ⟨(2670,2727),[21]⟩,
  ⟨(2679,2730),[45]⟩,
  ⟨(2691,2694),[24, 42]⟩,
  ⟨(2691,2754),[12, 52]⟩,
  ⟨(2694,2739),[28, 37]⟩,
  ⟨(2713,2716),[20, 32]⟩,
  ⟨(2725,2740),[26, 38]⟩,
  ⟨(2727,2730),[47]⟩,
  ⟨(2737,2740),[34]⟩,
  ⟨(2739,2754),[10, 54]⟩,
  ⟨(2749,2764),[25]⟩,
  ⟨(2802,2811),[49]⟩,
  ⟨(2823,2826),[55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1375
