module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1330
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(287, 287), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (287, 287), (287, 287), (282, 283), (287, 287), (282, 283), (287, 287)]
def word : Nat → Nat := fun i => (masks0_129[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1138,1140),[0, 4, 28, 29, 43]⟩,
  ⟨(1697,1702),[1, 2, 5, 7, 8, 11, 17, 22, 31, 36]⟩,
  ⟨(1702,1706),[3, 15, 25, 30, 42]⟩,
  ⟨(2266,2272),[13, 16, 24, 33, 39]⟩,
  ⟨(2271,2276),[6, 12, 18, 20, 21, 23, 26, 27, 32, 34, 35, 37, 40, 41, 44, 45, 46, 48, 49, 51]⟩,
  ⟨(2820,2830),[9]⟩,
  ⟨(2830,2838),[10, 14, 19, 38, 50]⟩,
  ⟨(2845,2850),[47, 52]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1330
