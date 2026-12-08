module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2475
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(223, 224), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (279, 256), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304), (303, 304)]
def word : Nat → Nat := fun i => (masks1_32[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1696,1714),[1, 29]⟩,
  ⟨(1738,1744),[0, 3, 7, 14, 57, 109]⟩,
  ⟨(1776,1794),[2, 5, 27, 37, 135, 188]⟩,
  ⟨(1818,1824),[8, 17, 21, 26, 31, 50, 58, 61, 80, 124, 141, 161, 169, 189]⟩,
  ⟨(2304,2320),[19, 187]⟩,
  ⟨(2344,2352),[22, 25, 35, 66, 137, 162]⟩,
  ⟨(2384,2400),[9, 30, 44, 59, 64, 154]⟩,
  ⟨(2424,2432),[4, 40, 72, 112, 116, 177, 212]⟩,
  ⟨(2912,2926),[6, 10, 13, 23, 28, 38, 48, 51, 60, 63, 86, 114, 136, 139, 142, 147, 163, 195]⟩,
  ⟨(2950,2960),[12, 18, 32, 39, 46, 55, 62, 73, 76, 79, 83, 87, 117, 125, 129, 152, 165, 168, 173, 181, 190, 192]⟩,
  ⟨(2992,3006),[16, 20, 24, 33, 49, 54, 81, 84, 85, 91, 98, 111, 122, 127, 140, 164, 170, 180, 191, 194, 207, 209]⟩,
  ⟨(3030,3040),[11, 15, 42, 56, 65, 69, 82, 89, 96, 99, 110, 121, 130, 138, 149, 157, 159, 174, 185, 193, 196, 204]⟩,
  ⟨(3520,3532),[34, 45, 67, 71, 74, 78, 97, 118, 155, 158, 167, 179, 186, 203, 206, 210]⟩,
  ⟨(3556,3568),[43, 53, 90, 93, 108, 113, 120, 144, 156, 160, 178, 184, 200, 205, 208, 211]⟩,
  ⟨(3600,3612),[41, 52, 68, 70, 75, 77, 88, 101, 103, 115, 119, 131, 145, 148, 175, 201]⟩,
  ⟨(3636,3648),[36, 47, 92, 126, 133, 143, 166, 171]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffb1fff3eeffffd3bffaef7fff0af3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4128,4138),[94, 102, 105, 123, 128, 132, 146, 151, 172, 176, 182, 197]⟩,
  ⟨(4162,4176),[95, 100, 104, 150]⟩,
  ⟨(4208,4218),[106, 134, 183, 198]⟩,
  ⟨(4242,4256),[107, 153, 199, 202]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffb1fff3eeffffd3bffaef7fff0af3fffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2475
