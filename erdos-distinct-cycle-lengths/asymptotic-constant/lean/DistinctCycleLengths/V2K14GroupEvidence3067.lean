module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3067
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(326, 323), (330, 343), (262, 302), (275, 275), (287, 287), (265, 266), (34, 74), (58, 98)]
def word : Nat → Nat := fun i => (masks0_8[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(913,1006),[1]⟩,
  ⟨(919,1000),[6]⟩,
  ⟨(921,932),[3]⟩,
  ⟨(921,998),[0]⟩,
  ⟨(1174,1252),[5]⟩,
  ⟨(1190,1284),[4]⟩,
  ⟨(1310,1400),[2]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3067
