module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R872
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(285, 284), (280, 281), (276, 276), (304, 303), (276, 276), (276, 276), (276, 276), (276, 276), (276, 276), (285, 284), (285, 284), (276, 276), (276, 276), (285, 284), (285, 284)]
def word : Nat → Nat := fun i => (masks0_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1122),[0, 2, 27, 42]⟩,
  ⟨(1152,1154),[28]⟩,
  ⟨(1384,1385),[7]⟩,
  ⟨(1407,1408),[3]⟩,
  ⟨(1672,1674),[1, 26, 41]⟩,
  ⟨(1704,1706),[14, 29]⟩,
  ⟨(1953,1954),[8, 9, 10, 17, 18, 19, 31, 32, 33, 47]⟩,
  ⟨(1975,1978),[4, 5, 6, 21, 22, 23, 35, 36, 37, 43]⟩,
  ⟨(2224,2226),[25, 40]⟩,
  ⟨(2256,2258),[12, 15, 30]⟩,
  ⟨(2521,2524),[20, 34, 48, 49, 50]⟩,
  ⟨(2543,2548),[24, 38, 44, 45, 46]⟩,
  ⟨(2776,2778),[39]⟩,
  ⟨(2808,2810),[11, 13, 16, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R872
