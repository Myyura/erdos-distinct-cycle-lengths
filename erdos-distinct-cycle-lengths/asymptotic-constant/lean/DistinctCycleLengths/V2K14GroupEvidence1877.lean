module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1877
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 269), (267, 269), (267, 269), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301), (299, 301)]
def word : Nat → Nat := fun i => (masks1_10[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1431,1441),[1, 3, 14]⟩,
  ⟨(1495,1505),[2, 9, 51, 60, 86]⟩,
  ⟨(1730,1742),[0, 7, 17, 29, 37, 56, 57]⟩,
  ⟨(1794,1806),[18, 25, 83, 91, 106]⟩,
  ⟨(2029,2043),[4, 21, 31, 59]⟩,
  ⟨(2093,2107),[19, 28, 33, 69]⟩,
  ⟨(2328,2344),[5, 6, 16, 23, 52, 72, 84, 90]⟩,
  ⟨(2392,2408),[8, 36, 46, 62, 79]⟩,
  ⟨(2627,2645),[10, 11, 15, 20, 27, 32, 39, 40, 44, 58, 61, 65, 68, 85, 87, 93, 94, 102, 103]⟩,
  ⟨(2691,2709),[41, 76, 92, 101, 108]⟩,
  ⟨(2926,2946),[13, 24, 26, 30, 35, 38, 48, 53, 63, 64, 71, 73, 80, 89, 99, 105, 107]⟩,
  ⟨(2990,3010),[42, 70, 100]⟩,
  ⟨(3225,3247),[12, 22, 34, 49, 50, 54, 55, 74, 75, 77, 81, 82, 88, 97]⟩,
  ⟨(3289,3311),[45, 66]⟩,
  ⟨(3524,3548),[43, 47, 67, 78, 95, 96, 98, 104]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1877
