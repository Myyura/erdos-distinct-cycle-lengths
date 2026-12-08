module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R608
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(363, 356), (252, 256), (252, 256), (325, 327), (325, 327), (325, 327), (325, 327), (290, 285), (325, 327), (290, 285), (325, 327), (290, 285)]
def word : Nat → Nat := fun i => (masks0_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1224,1230),[0, 6, 15, 26]⟩,
  ⟨(1444,1451),[2, 3, 22]⟩,
  ⟨(1590,1593),[1, 7, 8, 13, 17]⟩,
  ⟨(1734,1736),[16]⟩,
  ⟨(1878,1880),[5, 11, 25]⟩,
  ⟨(2021,2024),[28]⟩,
  ⟨(2163,2170),[4, 14, 18, 19, 20, 23, 27]⟩,
  ⟨(2384,2390),[12, 21]⟩,
  ⟨(2454,2474),[9]⟩,
  ⟨(2530,2532),[10, 24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R608
