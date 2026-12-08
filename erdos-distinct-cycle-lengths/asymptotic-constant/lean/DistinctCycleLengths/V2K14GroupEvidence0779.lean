module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R779
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 306), (307, 306), (307, 306), (307, 306), (208, 210), (208, 210), (208, 210), (303, 300), (303, 300), (307, 306), (307, 306), (303, 300), (303, 300), (303, 300), (303, 300)]
def word : Nat → Nat := fun i => (masks0_156[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1212),[4, 9, 14]⟩,
  ⟨(1224,1228),[15, 28, 41]⟩,
  ⟨(1632,1636),[0, 1, 2, 3, 7, 11, 16, 19, 30, 35, 44, 51]⟩,
  ⟨(2232,2242),[5, 6, 8, 10, 12, 13, 24, 27, 34, 39, 46, 49]⟩,
  ⟨(2244,2250),[17, 18, 22, 25, 29, 31, 32, 38, 42, 43, 45, 48]⟩,
  ⟨(2844,2856),[20, 21, 23, 26, 33, 36, 37, 40, 47, 50, 52, 53]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 54 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 54 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R779
