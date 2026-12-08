module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2194
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(336, 326), (264, 263), (264, 263), (264, 263), (264, 263), (264, 263), (264, 263), (264, 263), (264, 263), (264, 263), (264, 263), (336, 326), (336, 326), (264, 263), (336, 326), (264, 263), (336, 326), (336, 326)]
def word : Nat → Nat := fun i => (masks1_24[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1178,1200),[0, 2, 13, 48, 53, 77]⟩,
  ⟨(1704,1728),[1, 12, 29, 47, 54, 72]⟩,
  ⟨(1904,1920),[3, 4, 5, 7, 14, 15, 16, 25, 32, 41, 56, 65]⟩,
  ⟨(2230,2256),[11, 22, 30, 46, 55, 71]⟩,
  ⟨(2556,2592),[6, 8, 9, 10, 17, 26, 27, 28, 33, 34, 35, 36, 37, 38, 42, 43, 44, 49, 50, 51, 57, 58, 59, 60, 61, 62, 66, 67, 68, 73, 74, 75, 78, 79, 80, 82, 86, 87, 88, 91]⟩,
  ⟨(2756,2784),[20, 23, 31, 45, 64, 70]⟩,
  ⟨(3156,3168),[18]⟩,
  ⟨(3208,3264),[39, 52, 63, 76, 81, 83, 84, 85, 89, 92, 93, 94]⟩,
  ⟨(3282,3312),[19, 21, 24, 40, 69, 90]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 95 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 95 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2194
