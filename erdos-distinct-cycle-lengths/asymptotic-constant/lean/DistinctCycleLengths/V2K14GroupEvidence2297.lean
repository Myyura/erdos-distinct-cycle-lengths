module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2297
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 314), (289, 290), (313, 314), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (289, 290), (313, 314), (289, 290), (289, 290), (313, 314), (313, 314), (289, 290), (313, 314)]
def word : Nat → Nat := fun i => (masks1_17[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1469,1474),[2, 15, 20, 50, 82]⟩,
  ⟨(1493,1498),[0, 26]⟩,
  ⟨(1517,1522),[55]⟩,
  ⟨(1758,1764),[1, 9, 33]⟩,
  ⟨(1782,1788),[5, 7, 29, 36, 85]⟩,
  ⟨(1806,1812),[3, 56, 62, 90]⟩,
  ⟨(2071,2078),[8, 18, 59, 70]⟩,
  ⟨(2095,2102),[22, 89]⟩,
  ⟨(2119,2126),[6, 108]⟩,
  ⟨(2336,2344),[31]⟩,
  ⟨(2360,2368),[19, 41, 69, 76]⟩,
  ⟨(2384,2392),[11, 16, 21, 28, 83, 105]⟩,
  ⟨(2408,2416),[58, 101]⟩,
  ⟨(2601,2610),[45]⟩,
  ⟨(2625,2634),[43]⟩,
  ⟨(2649,2658),[17, 24, 30, 35, 47, 57, 84, 91]⟩,
  ⟨(2673,2682),[4, 10, 27, 32, 53, 61, 63, 79, 99]⟩,
  ⟨(2697,2706),[37, 51, 75, 86, 102]⟩,
  ⟨(2914,2924),[44, 71]⟩,
  ⟨(2938,2948),[34]⟩,
  ⟨(2962,2972),[23, 38, 39, 73, 98]⟩,
  ⟨(2986,2996),[13, 25, 60, 65, 67, 87, 92, 107]⟩,
  ⟨(3010,3020),[54, 64, 88, 95]⟩,
  ⟨(3251,3262),[40, 68, 72]⟩,
  ⟨(3275,3286),[14, 42, 66, 77, 93, 96, 100]⟩,
  ⟨(3299,3310),[12, 74, 94, 104, 106]⟩,
  ⟨(3323,3334),[81]⟩,
  ⟨(3516,3528),[46]⟩,
  ⟨(3540,3552),[49, 78, 97, 103]⟩,
  ⟨(3564,3576),[48, 52, 80]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2297
