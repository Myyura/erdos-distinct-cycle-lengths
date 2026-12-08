module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2292
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 295), (294, 295), (318, 319), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295)]
def word : Nat → Nat := fun i => (masks1_67[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1470,1475),[1, 12, 21, 138, 159]⟩,
  ⟨(1494,1499),[3]⟩,
  ⟨(1764,1770),[7, 16, 46, 58, 61, 202]⟩,
  ⟨(1788,1794),[0, 28, 109]⟩,
  ⟨(2058,2065),[4, 9, 14, 50, 56, 63, 80, 113, 144, 180, 200]⟩,
  ⟨(2082,2089),[11, 30, 42, 49, 57, 111, 158]⟩,
  ⟨(2352,2360),[6, 18, 23, 29, 34, 78, 87, 136, 153, 167]⟩,
  ⟨(2376,2384),[5, 8, 17, 59, 162]⟩,
  ⟨(2646,2655),[27, 32, 40, 62, 70, 112, 128, 151, 186]⟩,
  ⟨(2670,2679),[2, 19, 22, 165, 181]⟩,
  ⟨(2940,2950),[25, 52, 65, 68, 71, 79, 98, 110, 115, 118, 122, 132, 141, 145, 156, 161, 182, 184, 189, 192, 195]⟩,
  ⟨(2964,2974),[13, 24, 36, 44, 47, 51, 53, 60, 67, 86, 102, 117, 125, 131, 147, 160, 168, 175, 183, 196, 203]⟩,
  ⟨(3234,3245),[20, 31, 39, 43, 54, 73, 76, 85, 95, 105, 106, 121, 140, 150, 163, 171, 187, 197, 205]⟩,
  ⟨(3258,3269),[10, 15, 26, 33, 38, 64, 69, 74, 81, 84, 90, 100, 104, 114, 119, 123, 139, 149, 152, 164, 172, 176, 199]⟩,
  ⟨(3528,3540),[37, 41, 45, 83, 88, 103, 127, 148, 178, 206]⟩,
  ⟨(3552,3564),[35, 66, 72, 77, 92, 97, 101, 116, 137, 154, 155, 166, 170, 174, 191]⟩,
  ⟨(3822,3835),[89, 91, 99, 120, 124, 130, 134, 157, 177, 194]⟩,
  ⟨(3846,3859),[48, 55, 75, 82, 96, 129, 135, 143, 169, 185, 188, 193, 198, 204]⟩,
  ⟨(4116,4130),[93, 107, 126, 173]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7dffbff7fffffffbbfdfffffefffbfffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4140,4154),[94, 108, 133, 142, 146, 179, 190, 201]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7dffbff7fffffffbbfdfffffefffbfffffffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 207 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2292
