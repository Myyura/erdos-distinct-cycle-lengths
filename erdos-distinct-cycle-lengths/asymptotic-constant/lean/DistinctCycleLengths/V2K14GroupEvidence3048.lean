module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3048
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(341, 342), (146, 147), (341, 342), (317, 381), (268, 269), (292, 293), (48, 112), (121, 185)]
def word : Nat → Nat := fun i => (masks0_13[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(924,1055),[2]⟩,
  ⟨(925,1055),[0, 5]⟩,
  ⟨(974,977),[3]⟩,
  ⟨(1216,1348),[6]⟩,
  ⟨(1217,1348),[4]⟩,
  ⟨(1315,1446),[1]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f := by decide +kernel
theorem ends0 : part0.all (groupCheck 7 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7f
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 7 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3048
