module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1760
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 271), (270, 271), (270, 271), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303), (302, 303)]
def word : Nat → Nat := fun i => (masks1_57[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1446,1451),[1, 7, 107]⟩,
  ⟨(1510,1515),[15, 29, 89, 178]⟩,
  ⟨(1748,1754),[0, 3]⟩,
  ⟨(1812,1818),[10, 26, 95, 113, 135]⟩,
  ⟨(2050,2057),[2, 5, 8, 18, 30, 52, 111]⟩,
  ⟨(2114,2121),[6, 11, 25, 68, 82, 98, 108, 139, 167]⟩,
  ⟨(2352,2360),[9, 16, 22, 31, 36, 59, 66, 70, 80, 81, 109, 115, 123, 134, 160]⟩,
  ⟨(2416,2424),[54, 60, 101, 158, 164, 196]⟩,
  ⟨(2654,2663),[24, 88, 93, 94, 97, 130, 136, 142, 174]⟩,
  ⟨(2718,2727),[38, 117, 125, 131, 146]⟩,
  ⟨(2956,2966),[4, 13, 14, 17, 20, 23, 27, 32, 34, 90, 96, 99, 104, 110, 114, 116, 118, 137, 138, 176, 197]⟩,
  ⟨(3020,3030),[21, 35, 49, 71, 85, 92, 119, 129, 143, 151, 173, 177, 179, 189]⟩,
  ⟨(3258,3269),[12, 19, 28, 33, 37, 42, 47, 50, 53, 56, 61, 62, 69, 72, 74, 77, 83, 86, 102, 112, 120, 121, 127, 140, 141, 149, 150, 162, 165, 168, 170, 183, 184, 198, 202]⟩,
  ⟨(3322,3333),[64, 75, 105, 155, 163, 186, 195]⟩,
  ⟨(3560,3572),[39, 44, 48, 55, 58, 63, 67, 76, 84, 100, 103, 124, 132, 133, 144, 147, 148, 154, 157, 161, 169, 172, 188, 193, 194]⟩,
  ⟨(3624,3636),[79, 185, 204]⟩,
  ⟨(3862,3875),[40, 41, 43, 45, 65, 73, 78, 87, 91, 106, 122, 126, 128, 145, 156, 159, 166, 171, 175, 181, 182, 187, 190, 192, 199]⟩,
  ⟨(3926,3939),[46, 57, 200]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x15ff7feffffffcfffffffffffffffffffffffff7ffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4164,4178),[51, 152, 153, 180, 191, 201, 203]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x15ff7feffffffcfffffffffffffffffffffffff7ffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1760
