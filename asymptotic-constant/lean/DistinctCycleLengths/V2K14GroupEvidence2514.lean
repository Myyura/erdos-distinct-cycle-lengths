module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2514
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278)]
def word : Nat → Nat := fun i => (masks1_25[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1112),[0, 2, 27, 42, 52, 76]⟩,
  ⟨(1662,1668),[1, 3, 7, 26, 28, 41, 53, 66]⟩,
  ⟨(2216,2224),[4, 5, 6, 8, 9, 10, 14, 17, 18, 19, 21, 22, 23, 25, 29, 31, 32, 33, 35, 36, 37, 40, 43, 47, 54, 55, 56, 57, 59, 60, 61, 65, 67, 71, 77, 81]⟩,
  ⟨(2770,2780),[12, 15, 20, 24, 30, 34, 38, 39, 44, 45, 46, 48, 49, 50, 58, 62, 64, 68, 69, 70, 72, 73, 74, 75, 78, 79, 80, 82, 83, 84, 86, 87, 88, 90, 91, 92]⟩,
  ⟨(3324,3336),[11, 13, 16, 51, 63, 85, 89, 93]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2514
