module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1277
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 290), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (279, 280), (290, 290), (290, 290), (279, 280), (279, 280), (290, 290)]
def word : Nat → Nat := fun i => (masks0_81[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1127,1130),[0, 1, 7, 18]⟩,
  ⟨(1138,1140),[13, 14]⟩,
  ⟨(1685,1690),[3, 6, 12, 16]⟩,
  ⟨(1696,1700),[2, 4, 8, 10, 17, 19, 23, 25]⟩,
  ⟨(1707,1710),[11, 15, 21, 24]⟩,
  ⟨(2232,2240),[5]⟩,
  ⟨(2265,2270),[9, 20, 26, 27]⟩,
  ⟨(2276,2280),[22]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1277
