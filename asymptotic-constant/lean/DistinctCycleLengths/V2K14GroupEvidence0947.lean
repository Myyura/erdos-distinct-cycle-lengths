module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R947
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 290), (291, 292), (291, 292), (291, 292), (291, 292), (290, 290), (290, 290), (291, 292), (291, 292), (291, 292), (291, 292), (290, 290)]
def word : Nat → Nat := fun i => (masks0_98[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1162,1164),[0, 18]⟩,
  ⟨(1163,1166),[1, 3, 7, 24]⟩,
  ⟨(1743,1746),[2, 8, 13, 14]⟩,
  ⟨(1744,1748),[5, 6, 10, 11, 16, 17, 21, 22]⟩,
  ⟨(1745,1750),[4, 19, 23, 25]⟩,
  ⟨(2324,2328),[9]⟩,
  ⟨(2325,2330),[12, 15, 20, 26]⟩,
  ⟨(2328,2336),[27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R947
