module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1755
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(342, 343), (236, 237), (236, 237), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306), (305, 306)]
def word : Nat → Nat := fun i => (masks1_32[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1692,1698),[8, 17, 31, 161]⟩,
  ⟨(1798,1804),[0, 1, 3, 7, 14, 29, 57, 109]⟩,
  ⟨(1830,1836),[2, 5, 21, 26, 27, 37, 50, 58, 61, 80, 124, 135, 141, 169, 188, 189]⟩,
  ⟨(2302,2310),[9, 30, 72, 112]⟩,
  ⟨(2408,2416),[19, 22, 25, 35, 66, 137, 162, 187]⟩,
  ⟨(2440,2448),[4, 40, 44, 59, 64, 116, 154, 177, 212]⟩,
  ⟨(2912,2922),[11, 15, 16, 20, 33, 54, 56, 65, 69, 85, 89, 110, 111, 130, 149, 164, 185, 194, 196, 204]⟩,
  ⟨(3018,3028),[6, 10, 12, 13, 18, 23, 28, 32, 38, 39, 46, 48, 51, 55, 60, 62, 63, 73, 76, 79, 83, 86, 87, 114, 117, 125, 129, 136, 139, 142, 147, 152, 163, 165, 168, 173, 181, 190, 192, 195]⟩,
  ⟨(3050,3060),[24, 42, 49, 81, 82, 84, 91, 96, 98, 99, 121, 122, 127, 138, 140, 157, 159, 170, 174, 180, 191, 193, 207, 209]⟩,
  ⟨(3522,3534),[36, 52, 68, 70, 75, 77, 88, 103, 115, 131, 133, 143, 145, 148, 166, 201]⟩,
  ⟨(3628,3640),[34, 43, 45, 53, 67, 71, 74, 78, 90, 93, 97, 108, 113, 118, 120, 144, 155, 156, 158, 160, 167, 178, 179, 184, 186, 200, 203, 205, 206, 208, 210, 211]⟩,
  ⟨(3660,3672),[41, 47, 92, 101, 119, 126, 171, 175]⟩,
  ⟨(4132,4146),[106, 107, 134, 153, 183, 198, 199, 202]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffdfffbeefffff3bffeef7fffcaf3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4238,4252),[94, 95, 100, 102, 104, 105, 123, 128, 132, 146, 150, 151, 172, 176, 182, 197]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1fffdfffbeefffff3bffeef7fffcaf3fffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1755
