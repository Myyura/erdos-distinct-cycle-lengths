module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1297
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 291), (268, 267), (289, 291), (289, 291), (268, 267), (289, 291), (268, 267), (289, 291), (289, 291), (268, 267), (289, 291), (289, 291)]
def word : Nat → Nat := fun i => (masks0_101[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1116),[1, 3, 7, 19]⟩,
  ⟨(1156,1164),[0, 23]⟩,
  ⟨(1692,1698),[2, 4, 5, 6, 8, 9, 10, 13, 14, 15, 16, 18, 21, 24, 25, 26]⟩,
  ⟨(2228,2232),[11, 20]⟩,
  ⟨(2270,2280),[12, 17, 22, 27]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 28 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 28 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1297
