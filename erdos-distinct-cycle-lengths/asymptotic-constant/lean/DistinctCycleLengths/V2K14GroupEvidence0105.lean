module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R105
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 310), (244, 248), (305, 310), (316, 320), (316, 320), (255, 258), (255, 258), (316, 320), (316, 320), (316, 320), (316, 320), (316, 320), (300, 304), (316, 320), (316, 320)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1436,1456),[0, 1, 7, 29]⟩,
  ⟨(1442,1460),[13]⟩,
  ⟨(1458,1476),[44]⟩,
  ⟨(1542,1564),[3]⟩,
  ⟨(1558,1580),[15]⟩,
  ⟨(1564,1584),[6, 40]⟩,
  ⟨(1580,1600),[18, 50]⟩,
  ⟨(1736,1760),[5, 11]⟩,
  ⟨(1752,1776),[16, 43]⟩,
  ⟨(1774,1796),[8, 31]⟩,
  ⟨(1874,1900),[2, 36]⟩,
  ⟨(1880,1904),[19, 56]⟩,
  ⟨(2368,2400),[4, 14, 33, 41]⟩,
  ⟨(2384,2416),[9, 17, 23, 30, 46, 51]⟩,
  ⟨(2390,2420),[27, 48]⟩,
  ⟨(2490,2524),[22, 53]⟩,
  ⟨(2528,2560),[39]⟩,
  ⟨(2684,2720),[12, 20, 21, 26, 28, 35, 47, 49, 54, 55]⟩,
  ⟨(2700,2736),[10, 24, 32, 37, 38, 45]⟩,
  ⟨(2706,2740),[34]⟩,
  ⟨(2722,2756),[25]⟩,
  ⟨(2806,2844),[42]⟩,
  ⟨(2822,2860),[52]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R105
