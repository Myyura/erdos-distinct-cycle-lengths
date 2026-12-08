module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1398
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 284), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (284, 284), (284, 284), (275, 276), (275, 276), (284, 284), (284, 284)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1120),[0, 2, 28, 29, 43]⟩,
  ⟨(1659,1664),[3, 4, 5, 7, 8, 9, 18, 22, 32, 36]⟩,
  ⟨(1668,1672),[1, 15, 27, 30, 42]⟩,
  ⟨(2218,2224),[13, 16, 26, 31, 41]⟩,
  ⟨(2227,2232),[6, 10, 19, 20, 21, 23, 24, 25, 33, 34, 35, 37, 38, 39, 44, 45, 46, 48, 49, 50]⟩,
  ⟨(2750,2760),[11]⟩,
  ⟨(2768,2776),[12, 14, 17, 40, 52]⟩,
  ⟨(2795,2800),[47, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1398
