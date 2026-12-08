module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R220
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(279, 276), (303, 305), (303, 305), (303, 305), (303, 305), (303, 305), (303, 305), (279, 276), (279, 276), (303, 305), (303, 305), (279, 276)]
def word : Nat → Nat := fun i => (masks0_90[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1162,1164),[0, 13, 14, 22]⟩,
  ⟨(1212,1220),[1, 3]⟩,
  ⟨(1770,1772),[2, 4, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 23, 25]⟩,
  ⟨(2324,2328),[24, 26]⟩,
  ⟨(2376,2382),[5, 7, 20, 27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R220
