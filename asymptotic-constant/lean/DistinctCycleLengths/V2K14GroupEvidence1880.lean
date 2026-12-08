module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1880
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(354, 355), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294), (293, 294)]
def word : Nat → Nat := fun i => (masks1_41[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1465,1470),[1, 7, 17, 47, 64, 182]⟩,
  ⟨(1526,1531),[3]⟩,
  ⟨(1758,1764),[29, 120, 134, 163]⟩,
  ⟨(1819,1825),[0, 14, 55]⟩,
  ⟨(2051,2058),[13, 18, 36, 59, 105, 118, 136, 156, 178]⟩,
  ⟨(2112,2119),[2, 8, 16, 32, 63, 104, 130]⟩,
  ⟨(2344,2352),[6, 11, 15, 24, 25, 35, 48, 53, 56, 61, 66, 77, 139, 172, 187, 193]⟩,
  ⟨(2405,2413),[5, 9, 10, 43, 183]⟩,
  ⟨(2637,2646),[4, 33, 46, 72, 76, 95, 131, 191, 201]⟩,
  ⟨(2698,2707),[21, 45, 57, 168, 190]⟩,
  ⟨(2930,2940),[20, 67, 70, 82, 90, 93, 107, 108, 112, 146, 148, 171, 176, 194]⟩,
  ⟨(2991,3001),[23, 30, 34, 39, 49, 65, 78, 81, 106, 111, 121, 122, 132, 135, 138, 147, 159, 164, 170, 175, 188]⟩,
  ⟨(3223,3234),[22, 27, 42, 51, 58, 68, 74, 85, 91, 103, 109, 115, 128, 141, 144, 151, 162, 173, 179, 186, 200]⟩,
  ⟨(3284,3295),[12, 19, 28, 31, 37, 50, 54, 60, 69, 73, 88, 119, 126, 137, 142, 149, 157, 165, 177, 185, 189]⟩,
  ⟨(3516,3528),[40, 44, 87, 100, 117, 123, 129, 133, 150, 160, 167, 184, 203]⟩,
  ⟨(3577,3589),[26, 38, 52, 62, 71, 75, 79, 97, 101, 125, 143, 158, 192, 197, 204]⟩,
  ⟨(3809,3822),[80, 84, 99, 114, 124, 154, 166, 169, 196]⟩,
  ⟨(3870,3883),[41, 83, 86, 92, 96, 102, 110, 113, 116, 127, 140, 145, 152, 153, 161, 174, 180, 199, 202]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fb7ffdffffff7fffffffffffffbbdffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4102,4116),[98, 181, 198]⟩,
  ⟨(4163,4177),[89, 94, 155, 195]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1fb7ffdffffff7fffffffffffffbbdffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 205 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1880
