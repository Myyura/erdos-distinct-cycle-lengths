module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R128
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(347, 348), (314, 315), (314, 315), (347, 348), (347, 348), (347, 348)]
def word : Nat → Nat := fun i => (masks0_1[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(975,978),[0]⟩,
  ⟨(1008,1011),[1, 3]⟩,
  ⟨(1041,1044),[6]⟩,
  ⟨(1322,1326),[5]⟩,
  ⟨(1355,1359),[2, 4]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R128
