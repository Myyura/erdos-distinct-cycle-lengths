module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R138
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 272), (291, 293), (291, 293), (291, 293), (291, 293), (291, 293), (291, 293), (275, 272), (275, 272), (291, 293), (291, 293), (275, 272)]
def word : Nat → Nat := fun i => (masks0_90[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1130,1132),[0, 13, 14, 22]⟩,
  ⟨(1164,1172),[1, 3]⟩,
  ⟨(1714,1716),[2, 4, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 23, 25]⟩,
  ⟨(2260,2264),[24, 26]⟩,
  ⟨(2296,2302),[5, 7, 20, 27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R138
