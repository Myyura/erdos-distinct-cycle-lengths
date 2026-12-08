module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2517
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295)]
def word : Nat → Nat := fun i => (masks1_47[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1460,1475),[0, 1, 3, 22, 41, 58, 104, 168]⟩,
  ⟨(1752,1770),[2, 5, 7, 29, 68, 128, 203]⟩,
  ⟨(2044,2065),[11, 15, 18, 27, 30, 33, 55, 127, 179, 181]⟩,
  ⟨(2336,2360),[4, 10, 12, 17, 23, 25, 37, 44, 46, 56, 57, 73, 76, 78, 105, 120, 131, 134, 138, 154, 157, 161, 177]⟩,
  ⟨(2628,2655),[6, 8, 9, 24, 31, 36, 39, 42, 60, 62, 69, 74, 77, 91, 101, 106, 109, 112, 114, 130, 132, 153, 156, 169, 191, 199]⟩,
  ⟨(2920,2950),[13, 16, 19, 28, 32, 34, 35, 51, 54, 59, 70, 83, 84, 90, 110, 113, 117, 129, 166, 173, 180, 182, 192, 195, 201]⟩,
  ⟨(3212,3245),[14, 20, 21, 26, 38, 45, 47, 53, 61, 67, 75, 80, 81, 94, 97, 107, 118, 119, 133, 135, 139, 142, 144, 150, 155, 158, 162, 164, 172, 174, 178, 183, 187, 190]⟩,
  ⟨(3504,3540),[40, 43, 48, 49, 63, 64, 65, 71, 79, 82, 88, 93, 95, 98, 102, 108, 111, 116, 122, 124, 136, 140, 141, 143, 149, 151, 152, 159, 160, 163, 170, 171, 184, 189, 193, 198, 200]⟩,
  ⟨(3796,3835),[50, 52, 66, 72, 85, 86, 87, 92, 99, 100, 103, 115, 121, 126, 137, 147, 148, 167, 175, 185, 194, 196, 197, 202]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffebfeffdffff9ffffd7fffffefdffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 204 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4088,4130),[89, 96, 123, 125, 145, 146, 165, 176, 186, 188]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0xfffebfeffdffff9ffffd7fffffefdffffffffffffffffffffff = some 0xfffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 204 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 204 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2517
