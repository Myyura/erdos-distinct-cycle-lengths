module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1757
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(249, 249), (325, 326), (325, 326), (375, 377), (225, 225), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301)]
def word : Nat → Nat := fun i => (masks1_32[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1699,1703),[0, 1, 7, 29]⟩,
  ⟨(1800,1806),[2, 5, 21, 26, 27, 37, 50, 58, 61, 80, 124, 135, 141, 169, 188, 189]⟩,
  ⟨(1849,1855),[3, 14, 57, 109]⟩,
  ⟨(1850,1856),[8, 17, 31, 161]⟩,
  ⟨(2299,2305),[19, 25, 162, 187]⟩,
  ⟨(2400,2408),[4, 40, 44, 59, 64, 116, 154, 177, 212]⟩,
  ⟨(2449,2457),[22, 35, 66, 137]⟩,
  ⟨(2450,2458),[9, 30, 72, 112]⟩,
  ⟨(2899,2907),[10, 18, 28, 32, 38, 39, 48, 55, 62, 63, 73, 79, 114, 129, 139, 147, 163, 168, 190, 195]⟩,
  ⟨(3000,3010),[24, 42, 49, 81, 82, 84, 91, 96, 98, 99, 121, 122, 127, 138, 140, 157, 159, 170, 174, 180, 191, 193, 207, 209]⟩,
  ⟨(3049,3059),[6, 12, 13, 23, 46, 51, 60, 76, 83, 86, 87, 117, 125, 136, 142, 152, 165, 173, 181, 192]⟩,
  ⟨(3050,3060),[11, 15, 16, 20, 33, 54, 56, 65, 69, 85, 89, 110, 111, 130, 149, 164, 185, 194, 196, 204]⟩,
  ⟨(3499,3509),[71, 74, 90, 97, 113, 120, 155, 156, 178, 179, 184, 186, 203, 205, 210, 211]⟩,
  ⟨(3600,3612),[41, 47, 92, 101, 119, 126, 171, 175]⟩,
  ⟨(3649,3661),[34, 43, 45, 53, 67, 78, 93, 108, 118, 144, 158, 160, 167, 200, 206, 208]⟩,
  ⟨(3650,3662),[36, 52, 68, 70, 75, 77, 88, 103, 115, 131, 133, 143, 145, 148, 166, 201]⟩,
  ⟨(4099,4111),[94, 95, 100, 104, 123, 132, 146, 150]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffb1fff3eeffffd7fffbefffff1bfffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4249,4263),[102, 105, 128, 151, 172, 176, 182, 197]⟩,
  ⟨(4250,4264),[106, 107, 134, 153, 183, 198, 199, 202]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffb1fff3eeffffd7fffbefffff1bfffffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1757
