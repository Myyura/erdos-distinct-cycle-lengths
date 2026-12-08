module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1341
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(276, 276), (346, 347), (277, 278), (277, 278), (138, 138), (277, 278), (277, 278), (346, 347), (346, 347), (346, 347), (276, 276), (288, 288)]
def word : Nat → Nat := fun i => (masks0_105[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(968,970),[13, 14]⟩,
  ⟨(1118,1120),[0, 2]⟩,
  ⟨(1384,1388),[7, 17]⟩,
  ⟨(1534,1538),[12, 15]⟩,
  ⟨(1660,1664),[1, 3, 5, 21, 23]⟩,
  ⟨(1672,1676),[4, 22]⟩,
  ⟨(1936,1940),[9, 19]⟩,
  ⟨(1948,1952),[8, 10, 18, 20]⟩,
  ⟨(2076,2082),[11, 16]⟩,
  ⟨(2224,2228),[6, 24]⟩,
  ⟨(2492,2500),[25]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1341
