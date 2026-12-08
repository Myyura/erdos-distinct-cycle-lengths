module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R490
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 276), (288, 289), (288, 292), (288, 292), (288, 292), (288, 292), (288, 292), (276, 276), (276, 276), (288, 292), (288, 292), (288, 276)]
def word : Nat → Nat := fun i => (masks0_82[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1133),[14]⟩,
  ⟨(1128,1136),[22]⟩,
  ⟨(1136,1140),[0, 13]⟩,
  ⟨(1152,1165),[3]⟩,
  ⟨(1152,1168),[1]⟩,
  ⟨(1704,1717),[6, 8, 16, 25]⟩,
  ⟨(1704,1720),[10, 12, 18, 23]⟩,
  ⟨(1716,1717),[4, 9, 15, 17]⟩,
  ⟨(1716,1720),[2, 11, 19, 21]⟩,
  ⟨(2268,2269),[26]⟩,
  ⟨(2268,2272),[24]⟩,
  ⟨(2280,2301),[27]⟩,
  ⟨(2280,2304),[20]⟩,
  ⟨(2292,2301),[5, 7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R490
