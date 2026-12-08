module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2518
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302)]
def word : Nat → Nat := fun i => (masks1_33[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1806,1812),[0, 1, 2, 3, 4, 7, 9, 14, 17, 21, 26, 27, 29, 31, 33, 53, 57, 58, 65, 77, 109, 124, 135, 144, 161, 166, 188, 189]⟩,
  ⟨(2408,2416),[5, 8, 18, 23, 25, 30, 36, 39, 44, 59, 62, 68, 72, 112, 116, 137, 151, 162, 180, 187, 212]⟩,
  ⟨(3010,3020),[6, 10, 11, 12, 13, 15, 16, 19, 20, 22, 24, 28, 32, 34, 35, 37, 42, 46, 48, 51, 52, 54, 55, 56, 60, 61, 66, 67, 69, 73, 76, 78, 79, 82, 83, 84, 85, 86, 87, 88, 92, 96, 98, 99, 110, 111, 113, 118, 121, 122, 125, 126, 129, 131, 136, 138, 139, 142, 143, 147, 149, 154, 156, 159, 163, 164, 165, 167, 168, 173, 174, 177, 183, 185, 190, 191, 192, 193, 194, 195, 196, 204, 207, 209]⟩,
  ⟨(3612,3624),[38, 40, 41, 43, 45, 47, 49, 50, 63, 64, 70, 71, 74, 75, 80, 81, 89, 90, 91, 93, 97, 101, 103, 108, 114, 115, 117, 119, 120, 127, 130, 133, 140, 141, 145, 148, 152, 153, 158, 160, 169, 170, 171, 175, 181, 182, 184, 186, 200, 201, 203, 205, 206, 208, 210, 211]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffb1ffff2efffd7bbffaef7fff0af3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 213 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4214,4228),[94, 95, 100, 102, 104, 105, 106, 107, 123, 128, 132, 134, 146, 150, 155, 157, 172, 176, 178, 179, 197, 198, 199, 202]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffb1ffff2efffd7bbffaef7fff0af3fffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2518
