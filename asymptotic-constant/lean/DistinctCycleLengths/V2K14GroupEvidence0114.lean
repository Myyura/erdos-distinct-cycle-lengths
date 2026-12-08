module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R114
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(286, 287), (312, 312), (286, 287), (312, 312), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (312, 312), (286, 287), (312, 312), (312, 312), (286, 287)]
def word : Nat → Nat := fun i => (masks0_144[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1196,1198),[3, 13, 14, 16, 26]⟩,
  ⟨(1430,1435),[6, 27]⟩,
  ⟨(1768,1772),[1, 9, 24, 30, 40]⟩,
  ⟨(2054,2059),[0, 2, 4, 5, 8, 10, 15, 18, 20, 22, 29, 31, 34, 35, 37, 39, 41, 42, 46, 50]⟩,
  ⟨(2340,2346),[11, 21, 28, 36, 43]⟩,
  ⟨(2678,2683),[12, 17, 19, 23, 25, 33, 44, 45, 48, 51]⟩,
  ⟨(2912,2920),[7, 32, 38, 47, 49]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R114
