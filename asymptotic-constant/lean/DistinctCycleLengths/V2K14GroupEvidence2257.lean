module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2257
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 290), (289, 290), (313, 313), (289, 290), (313, 313), (289, 290), (313, 313), (289, 290), (289, 290), (289, 290), (289, 290), (313, 313), (289, 290), (289, 290), (313, 313), (313, 313), (289, 290), (289, 290)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1469,1473),[2, 14, 51, 86]⟩,
  ⟨(1493,1496),[1, 3, 9, 60]⟩,
  ⟨(1758,1763),[0, 17]⟩,
  ⟨(1782,1786),[7, 18, 29, 37, 56, 83]⟩,
  ⟨(1806,1809),[25, 57, 91, 106]⟩,
  ⟨(2071,2076),[28, 31, 33, 69]⟩,
  ⟨(2095,2099),[4, 19, 21, 59]⟩,
  ⟨(2336,2343),[36, 46]⟩,
  ⟨(2360,2366),[79, 90]⟩,
  ⟨(2384,2389),[6, 8, 16, 23, 52, 62, 72, 84]⟩,
  ⟨(2408,2412),[5]⟩,
  ⟨(2625,2633),[10, 32, 44, 68]⟩,
  ⟨(2649,2656),[15, 20, 40, 85]⟩,
  ⟨(2673,2679),[27, 41, 61, 65, 76, 93, 101, 102]⟩,
  ⟨(2697,2702),[11, 39, 58, 87, 92, 94, 103, 108]⟩,
  ⟨(2938,2946),[24, 35, 71]⟩,
  ⟨(2962,2969),[13, 30, 38, 48, 70, 99]⟩,
  ⟨(2986,2992),[26, 42, 53, 63, 73, 89, 100, 105, 107]⟩,
  ⟨(3010,3015),[64, 80]⟩,
  ⟨(3227,3236),[45, 50]⟩,
  ⟨(3251,3259),[34, 49]⟩,
  ⟨(3275,3282),[22, 55, 75, 77, 82, 97]⟩,
  ⟨(3299,3305),[12, 54, 66, 74, 81, 88]⟩,
  ⟨(3468,3480),[47]⟩,
  ⟨(3540,3549),[43, 67, 78, 98]⟩,
  ⟨(3588,3595),[96, 104]⟩,
  ⟨(3612,3618),[95]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2257
