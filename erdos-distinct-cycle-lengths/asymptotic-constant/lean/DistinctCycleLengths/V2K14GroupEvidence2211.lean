module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2211
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(295, 296), (319, 319), (295, 296), (295, 296), (319, 319), (295, 296), (295, 296), (319, 319), (295, 296), (295, 296), (319, 319), (295, 296), (295, 296), (295, 296), (319, 319), (319, 319), (295, 296), (319, 319), (295, 296), (295, 296), (295, 296)]
def word : Nat → Nat := fun i => (masks1_32[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1794,1799),[0, 2, 27, 50, 57, 109, 124]⟩,
  ⟨(1818,1822),[1, 3, 5, 8, 14, 17, 26, 37, 58, 135, 141, 161, 169, 188]⟩,
  ⟨(1842,1845),[7, 21, 29, 31, 61, 80, 189]⟩,
  ⟨(2408,2414),[19, 22, 30, 64, 116, 137, 177]⟩,
  ⟨(2432,2437),[4, 9, 25, 35, 40, 44, 59, 66, 72, 112, 154, 162, 187, 212]⟩,
  ⟨(2974,2983),[6, 20, 117, 125, 127, 136, 180]⟩,
  ⟨(2998,3006),[28, 49, 60, 110, 122, 152, 173]⟩,
  ⟨(3022,3029),[13, 15, 18, 23, 38, 46, 48, 56, 63, 76, 83, 84, 86, 98, 111, 114, 121, 130, 138, 140, 142, 159, 164, 168, 170, 174, 192, 204]⟩,
  ⟨(3046,3052),[10, 12, 16, 24, 32, 39, 42, 51, 54, 55, 62, 65, 73, 79, 81, 82, 85, 87, 89, 91, 96, 99, 129, 139, 147, 149, 157, 163, 165, 181, 185, 190, 193, 194, 209]⟩,
  ⟨(3070,3075),[11, 33, 69, 191, 195, 196, 207]⟩,
  ⟨(3588,3598),[45, 78, 115, 118, 126, 160, 179]⟩,
  ⟨(3612,3621),[43, 77, 119, 148, 158, 167, 178]⟩,
  ⟨(3636,3644),[34, 36, 47, 67, 70, 75, 93, 97, 101, 108, 113, 120, 131, 133, 144, 155, 175, 186, 205, 206, 211]⟩,
  ⟨(3660,3667),[41, 52, 53, 68, 71, 74, 88, 90, 92, 103, 143, 145, 156, 166, 171, 184, 200, 201, 203, 208, 210]⟩,
  ⟨(4130,4144),[128]⟩,
  ⟨(4202,4213),[102, 123, 134, 151, 153, 172, 176]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffb1fff3fffffffbbffeffffff0ef3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4250,4259),[95, 100, 105, 107, 132, 150, 182]⟩,
  ⟨(4274,4282),[94, 106, 146, 183, 197, 199, 202]⟩,
  ⟨(4298,4305),[104, 198]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffb1fff3fffffffbbffeffffff0ef3fffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 213 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2211
