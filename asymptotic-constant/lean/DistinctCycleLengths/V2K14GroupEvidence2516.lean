module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2516
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289), (283, 289)]
def word : Nat → Nat := fun i => (masks1_108[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1156),[0, 7, 178]⟩,
  ⟨(1415,1445),[1, 3, 21, 30, 52, 99]⟩,
  ⟨(1981,2023),[2, 4, 8, 10, 14, 31, 57, 87, 98, 128, 158, 173]⟩,
  ⟨(2264,2312),[5, 6, 12, 13, 17, 22, 26, 27, 41, 49, 53, 58, 64, 69, 70, 71, 96, 97, 116, 121, 122, 123, 143, 151]⟩,
  ⟨(2547,2601),[9, 11, 19, 20, 29, 36, 38, 39, 45, 46, 62, 63, 65, 67, 86, 100, 105, 117, 119, 133, 140, 141, 147, 148, 159, 166]⟩,
  ⟨(2830,2890),[15, 18, 23, 32, 33, 34, 40, 42, 48, 50, 54, 59, 60, 82, 84, 85, 102, 103, 104, 110, 129, 134, 142, 144, 150, 152, 154, 155, 169, 174]⟩,
  ⟨(3113,3179),[24, 25, 28, 35, 55, 56, 66, 68, 72, 74, 88, 93, 101, 106, 118, 120, 124, 126, 138, 139, 157, 164, 171, 172]⟩,
  ⟨(3396,3468),[16, 37, 43, 47, 61, 77, 81, 90, 91, 92, 107, 111, 113, 130, 135, 136, 145, 149, 160, 161, 162, 167, 170, 175]⟩,
  ⟨(3679,3757),[44, 51, 73, 75, 78, 79, 80, 83, 89, 94, 108, 109, 112, 115, 125, 127, 131, 132, 146, 153, 156, 163, 176, 177]⟩,
  ⟨(3962,4046),[76, 95, 114, 137, 165, 168]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 179 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 179 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2516
