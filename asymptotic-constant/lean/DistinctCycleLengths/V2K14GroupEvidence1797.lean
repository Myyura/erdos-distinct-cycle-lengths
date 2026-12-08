module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1797
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 298), (302, 298), (302, 298), (302, 298), (238, 242), (238, 242), (238, 242), (278, 279), (278, 279), (278, 279), (288, 288), (302, 298), (302, 298), (278, 279), (278, 279), (278, 279), (288, 288), (288, 288)]
def word : Nat → Nat := fun i => (masks1_27[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1134),[1, 13, 15]⟩,
  ⟨(1192,1208),[28, 50, 72]⟩,
  ⟨(1636,1638),[3, 6, 14, 34, 62, 75]⟩,
  ⟨(1668,1674),[25]⟩,
  ⟨(1688,1692),[11, 17, 27]⟩,
  ⟨(2192,2196),[10, 18, 22, 42, 60, 90]⟩,
  ⟨(2212,2214),[0, 2, 4, 5, 8, 9, 16, 19, 23, 32, 33, 36, 51, 52, 63, 81, 87, 91]⟩,
  ⟨(2234,2240),[31, 40, 53, 56, 78, 84]⟩,
  ⟨(2768,2772),[7, 12, 20, 21, 24, 26, 44, 48, 61, 71, 79, 89]⟩,
  ⟨(2792,2796),[38, 46, 64, 68, 82, 86]⟩,
  ⟨(2810,2816),[29, 30, 37, 41, 43, 47, 54, 55, 58, 59, 65, 69, 73, 74, 76, 77, 80, 85]⟩,
  ⟨(3368,3372),[35, 39, 45, 49, 57, 66, 67, 70, 83, 88, 92, 93]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 94 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 94 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1797
