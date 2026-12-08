module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R280
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 310), (309, 309), (309, 310), (309, 309), (309, 310), (309, 310), (309, 309), (309, 310), (309, 309), (309, 310), (309, 310), (309, 310)]
def word : Nat → Nat := fun i => (masks0_59[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1236,1238),[13, 15]⟩,
  ⟨(1236,1240),[3, 18]⟩,
  ⟨(1545,1548),[0, 1, 4, 7, 10, 11, 16, 22]⟩,
  ⟨(1854,1858),[2, 9, 19, 27]⟩,
  ⟨(2163,2168),[5, 14, 17, 20, 21, 25, 26, 28]⟩,
  ⟨(2472,2476),[8, 12, 24]⟩,
  ⟨(2472,2478),[6, 23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R280
