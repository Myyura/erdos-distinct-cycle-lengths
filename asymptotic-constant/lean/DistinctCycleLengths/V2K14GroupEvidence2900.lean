module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2900
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(323, 324), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300)]
def word : Nat → Nat := fun i => (masks1_32[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1794,1800),[2, 5, 8, 17, 21, 26, 27, 31, 37, 50, 58, 61, 80, 124, 135, 141, 161, 169, 188, 189]⟩,
  ⟨(1818,1824),[0, 1, 3, 7, 14, 29, 57, 109]⟩,
  ⟨(2392,2400),[4, 9, 30, 40, 44, 59, 64, 72, 112, 116, 154, 177, 212]⟩,
  ⟨(2416,2424),[19, 22, 25, 35, 66, 137, 162, 187]⟩,
  ⟨(2990,3000),[11, 15, 16, 20, 24, 33, 42, 49, 54, 56, 65, 69, 81, 82, 84, 85, 89, 91, 96, 98, 99, 110, 111, 121, 122, 127, 130, 138, 140, 149, 157, 159, 164, 170, 174, 180, 185, 191, 193, 194, 196, 204, 207, 209]⟩,
  ⟨(3014,3024),[6, 10, 12, 13, 18, 23, 28, 32, 38, 39, 46, 48, 51, 55, 60, 62, 63, 73, 76, 79, 83, 86, 87, 114, 117, 125, 129, 136, 139, 142, 147, 152, 163, 165, 168, 173, 181, 190, 192, 195]⟩,
  ⟨(3588,3600),[36, 41, 47, 52, 68, 70, 75, 77, 88, 92, 101, 103, 115, 119, 126, 131, 133, 143, 145, 148, 166, 171, 175, 201]⟩,
  ⟨(3612,3624),[34, 43, 45, 53, 67, 71, 74, 78, 90, 93, 97, 108, 113, 118, 120, 144, 155, 156, 158, 160, 167, 178, 179, 184, 186, 200, 203, 205, 206, 208, 210, 211]⟩,
  ⟨(4186,4200),[106, 107, 134, 153, 183, 198, 199, 202]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffdfffbeefffff3bffeef7fffcaf3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4210,4224),[94, 95, 100, 102, 104, 105, 123, 128, 132, 146, 150, 151, 172, 176, 182, 197]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2900
