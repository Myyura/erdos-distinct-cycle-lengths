module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R924
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 271), (345, 341), (276, 273), (276, 273), (137, 135), (276, 273), (276, 273), (345, 341), (345, 341), (345, 341), (275, 271), (287, 283)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(953,965),[13, 14]⟩,
  ⟨(1100,1114),[0, 2]⟩,
  ⟨(1363,1379),[7, 17]⟩,
  ⟨(1511,1529),[12, 15]⟩,
  ⟨(1634,1654),[1, 3, 5, 21, 23]⟩,
  ⟨(1646,1666),[4, 22]⟩,
  ⟨(1905,1929),[9, 19]⟩,
  ⟨(1917,1941),[8, 10, 18, 20]⟩,
  ⟨(2045,2069),[11, 16]⟩,
  ⟨(2188,2216),[6, 24]⟩,
  ⟨(2456,2484),[25]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 26 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 26 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R924
