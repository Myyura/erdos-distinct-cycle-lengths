module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R607
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(243, 244), (304, 304), (304, 304), (304, 303), (255, 255), (316, 317), (316, 317), (316, 317), (316, 317), (316, 317), (316, 317), (316, 317), (316, 317), (316, 317), (316, 317)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1434,1437),[1, 3]⟩,
  ⟨(1483,1485),[15, 29]⟩,
  ⟨(1507,1509),[18, 40]⟩,
  ⟨(1556,1559),[0, 7]⟩,
  ⟨(1580,1585),[6, 13, 44, 50]⟩,
  ⟨(1750,1754),[2, 11]⟩,
  ⟨(1799,1802),[16, 36]⟩,
  ⟨(1823,1826),[19, 31]⟩,
  ⟨(1872,1876),[5, 43]⟩,
  ⟨(1896,1902),[8, 56]⟩,
  ⟨(2382,2388),[4, 9, 46, 53]⟩,
  ⟨(2431,2434),[17, 33]⟩,
  ⟨(2431,2436),[22, 23, 30, 41]⟩,
  ⟨(2455,2460),[27, 39]⟩,
  ⟨(2504,2510),[14, 51]⟩,
  ⟨(2528,2536),[48]⟩,
  ⟨(2698,2705),[10, 12, 45, 47, 52, 54]⟩,
  ⟨(2747,2751),[20, 26, 32, 38]⟩,
  ⟨(2747,2753),[21, 24, 28, 35, 37, 42]⟩,
  ⟨(2771,2777),[25, 34]⟩,
  ⟨(2820,2827),[49, 55]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R607
