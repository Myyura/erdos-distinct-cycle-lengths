module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1397
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 242), (242, 242), (242, 242), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314), (313, 314)]
def word : Nat → Nat := fun i => (masks0_115[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1423,1426),[0, 1, 3, 7, 15, 29]⟩,
  ⟨(1565,1570),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1736,1740),[2, 5, 11, 16, 36, 43]⟩,
  ⟨(1878,1884),[8, 19, 31, 56]⟩,
  ⟨(2362,2368),[4, 9, 14, 17, 22, 23, 30, 33, 41, 46, 51, 53]⟩,
  ⟨(2504,2512),[27, 39, 48]⟩,
  ⟨(2675,2682),[10, 12, 20, 21, 24, 26, 28, 32, 35, 37, 38, 42, 45, 47, 49, 52, 54, 55]⟩,
  ⟨(2817,2826),[25, 34]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1397
