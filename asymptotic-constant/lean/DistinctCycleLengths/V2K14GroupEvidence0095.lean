module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R95
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(241, 302), (241, 243), (241, 302), (313, 314), (313, 314), (313, 253), (313, 253), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1421,1426),[0, 1, 7, 29]⟩,
  ⟨(1421,1546),[3, 15]⟩,
  ⟨(1448,1565),[13, 44]⟩,
  ⟨(1565,1570),[6, 18, 40, 50]⟩,
  ⟨(1734,1740),[5, 11, 16, 43]⟩,
  ⟨(1734,1860),[2, 36]⟩,
  ⟨(1762,1878),[8, 31]⟩,
  ⟨(1878,1884),[19, 56]⟩,
  ⟨(2360,2366),[9, 30]⟩,
  ⟨(2360,2368),[4, 14, 17, 23, 33, 41, 46, 51]⟩,
  ⟨(2360,2488),[22, 53]⟩,
  ⟨(2390,2504),[27, 48]⟩,
  ⟨(2504,2512),[39]⟩,
  ⟨(2673,2680),[12, 24, 35, 45]⟩,
  ⟨(2673,2682),[10, 20, 21, 26, 28, 32, 37, 38, 47, 49, 54, 55]⟩,
  ⟨(2673,2802),[42, 52]⟩,
  ⟨(2704,2817),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R95
