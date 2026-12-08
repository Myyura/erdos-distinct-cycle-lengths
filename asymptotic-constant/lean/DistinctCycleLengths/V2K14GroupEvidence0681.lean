module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R681
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(243, 244), (302, 303), (302, 303), (267, 266), (253, 254), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1426,1431),[1, 3]⟩,
  ⟨(1440,1443),[15, 29]⟩,
  ⟨(1462,1465),[18, 40]⟩,
  ⟨(1546,1551),[0, 7]⟩,
  ⟨(1570,1575),[6, 13, 44, 50]⟩,
  ⟨(1740,1746),[2, 11]⟩,
  ⟨(1754,1758),[16, 36]⟩,
  ⟨(1776,1780),[19, 31]⟩,
  ⟨(1860,1866),[5, 43]⟩,
  ⟨(1884,1890),[8, 56]⟩,
  ⟨(2368,2376),[4, 9, 46, 53]⟩,
  ⟨(2380,2386),[17, 33]⟩,
  ⟨(2382,2388),[22, 23, 30, 41]⟩,
  ⟨(2404,2410),[27, 39]⟩,
  ⟨(2488,2496),[14, 51]⟩,
  ⟨(2512,2520),[48]⟩,
  ⟨(2682,2691),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2694,2701),[20, 26, 32, 38]⟩,
  ⟨(2696,2703),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2718,2725),[25, 34]⟩,
  ⟨(2802,2811),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R681
