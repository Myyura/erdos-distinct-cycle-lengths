module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1287
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 281), (279, 281), (279, 281), (279, 281), (279, 281), (279, 281), (279, 281), (279, 281), (279, 281), (284, 281), (284, 281), (279, 281), (279, 281), (284, 281), (284, 281)]
def word : Nat → Nat := fun i => (masks0_133[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1126),[0, 2, 27, 28, 42]⟩,
  ⟨(1395,1405),[3, 7]⟩,
  ⟨(1684,1686),[1, 14, 26, 29, 41]⟩,
  ⟨(1963,1967),[4, 5, 6, 8, 9, 10, 17, 18, 19, 21, 22, 23, 31, 32, 33, 35, 36, 37, 43, 47]⟩,
  ⟨(2242,2248),[12, 15, 25, 30, 40]⟩,
  ⟨(2529,2531),[20, 24, 34, 38, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2800,2810),[11, 13, 16, 39, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1287
