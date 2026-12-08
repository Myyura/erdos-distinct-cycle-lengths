module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R703
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 312), (307, 305), (311, 312), (307, 305), (311, 312), (311, 312), (307, 305), (311, 312), (307, 305), (311, 312), (311, 312), (311, 312)]
def word : Nat → Nat := fun i => (masks0_60[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1234,1236),[12, 14]⟩,
  ⟨(1240,1241),[1, 4]⟩,
  ⟨(1546,1547),[0, 6, 15, 22]⟩,
  ⟨(1551,1553),[3, 8, 17, 27]⟩,
  ⟨(1851,1854),[9, 10]⟩,
  ⟨(1862,1865),[16, 19]⟩,
  ⟨(2163,2165),[2, 11, 18, 24]⟩,
  ⟨(2169,2170),[5, 13, 20, 28]⟩,
  ⟨(2468,2472),[7]⟩,
  ⟨(2475,2476),[25, 26]⟩,
  ⟨(2480,2482),[23]⟩,
  ⟨(2488,2496),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R703
