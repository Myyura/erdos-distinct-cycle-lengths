module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1666
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 298), (305, 300), (309, 309), (301, 307), (326, 329), (412, 414)]
def word : Nat → Nat := fun i => (masks0_2[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(911,914),[3]⟩,
  ⟨(938,940),[1]⟩,
  ⟨(1012,1018),[0]⟩,
  ⟨(1039,1050),[6]⟩,
  ⟨(1233,1234),[5]⟩,
  ⟨(1327,1330),[4]⟩,
  ⟨(1348,1350),[2]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1666
