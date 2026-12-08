module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R286
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 313), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286), (284, 286), (316, 313), (316, 313), (284, 286), (284, 286), (316, 313), (316, 313)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1198,1200),[0, 2, 28, 29, 43]⟩,
  ⟨(1736,1743),[3, 4, 5, 7, 8, 9, 18, 22, 32, 36]⟩,
  ⟨(1768,1770),[1, 15, 27, 30, 42]⟩,
  ⟨(2336,2342),[13, 16, 26, 31, 41]⟩,
  ⟨(2368,2369),[6, 10, 19, 20, 21, 23, 24, 25, 33, 34, 35, 37, 38, 39, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2840,2860),[11]⟩,
  ⟨(2904,2914),[12, 14, 17, 40, 52]⟩,
  ⟨(2995,3000),[47, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R286
