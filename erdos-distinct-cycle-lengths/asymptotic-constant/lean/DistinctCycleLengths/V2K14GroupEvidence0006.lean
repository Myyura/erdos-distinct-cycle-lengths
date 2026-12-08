module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R6
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 273), (272, 273), (296, 297), (296, 297), (272, 273), (296, 297), (272, 273), (272, 273), (272, 273), (272, 273), (272, 273), (272, 273), (272, 273), (296, 297), (296, 297)]
def word : Nat → Nat := fun i => (masks0_118[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1140),[0, 6, 7, 14, 28]⟩,
  ⟨(1656,1662),[1, 3, 4, 11, 23, 26, 38, 45, 46, 51]⟩,
  ⟨(1680,1686),[5, 8, 19, 30, 40]⟩,
  ⟨(2224,2232),[13, 20, 29, 42, 47]⟩,
  ⟨(2248,2256),[2, 9, 10, 12, 15, 17, 18, 21, 22, 24, 27, 31, 32, 33, 34, 36, 39, 43, 44, 52]⟩,
  ⟨(2720,2730),[49]⟩,
  ⟨(2768,2778),[25, 35, 41, 48, 50]⟩,
  ⟨(2840,2850),[16, 37]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R6
