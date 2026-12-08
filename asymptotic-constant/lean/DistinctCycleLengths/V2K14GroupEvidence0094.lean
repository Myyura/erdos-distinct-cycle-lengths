module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R94
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(341, 342), (146, 147), (341, 342), (268, 269), (341, 342), (341, 342), (268, 269), (268, 269), (268, 269), (292, 293), (268, 269), (292, 293), (292, 293), (292, 293), (268, 269)]
def word : Nat → Nat := fun i => (masks0_158[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(974,977),[7, 26]⟩,
  ⟨(1120,1124),[6, 21, 30]⟩,
  ⟨(1510,1515),[3, 14]⟩,
  ⟨(1632,1638),[0, 12]⟩,
  ⟨(1656,1662),[24, 29]⟩,
  ⟨(1924,1931),[1, 4, 8, 15, 16, 19, 27, 37]⟩,
  ⟨(2046,2053),[2, 17]⟩,
  ⟨(2192,2200),[43]⟩,
  ⟨(2216,2224),[5, 9, 10, 18, 22, 23, 28, 31, 33, 39, 40, 42]⟩,
  ⟨(2508,2517),[11, 25, 32, 34, 35, 41, 44, 45]⟩,
  ⟨(2582,2591),[20, 38]⟩,
  ⟨(2800,2810),[36, 46]⟩,
  ⟨(2972,2982),[13]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7fffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 47 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7fffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 47 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R94
