module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2515
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299)]
def word : Nat → Nat := fun i => (masks1_29[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1490,1495),[29, 35, 55, 63]⟩,
  ⟨(1788,1794),[0, 1, 2, 3, 5, 7, 8, 14, 17, 21, 26, 27, 101, 116, 184, 185]⟩,
  ⟨(2086,2093),[31, 48, 56, 71, 127, 129, 135, 148, 155, 156, 159, 178]⟩,
  ⟨(2384,2392),[4, 9, 19, 22, 25, 104, 108, 183, 208]⟩,
  ⟨(2682,2691),[30, 32, 33, 34, 36, 41, 43, 46, 51, 53, 57, 58, 59, 62, 64, 67, 68, 74, 75, 79, 128, 133, 138, 142, 157, 162, 164, 170]⟩,
  ⟨(2980,2990),[6, 10, 11, 12, 13, 15, 16, 18, 20, 23, 24, 28, 81, 82, 90, 91, 102, 103, 106, 109, 113, 114, 117, 119, 121, 122, 186, 187, 188, 189, 190, 191, 192, 200, 203, 205]⟩,
  ⟨(3278,3289),[37, 38, 39, 42, 49, 50, 52, 54, 60, 61, 65, 69, 72, 73, 78, 80, 130, 131, 136, 137, 140, 144, 146, 147, 149, 152, 153, 154, 158, 160, 161, 163, 167, 171, 174, 177, 179, 180, 181, 182]⟩,
  ⟨(3576,3588),[83, 84, 85, 86, 87, 88, 89, 94, 95, 96, 98, 100, 105, 107, 110, 111, 112, 118, 123, 125, 196, 197, 199, 201, 202, 204, 206, 207]⟩,
  ⟨(3874,3887),[40, 44, 45, 47, 66, 70, 76, 77, 132, 134, 139, 141, 143, 145, 150, 151, 165, 166, 168, 169, 172, 173, 175, 176]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffb1ffffffffffffffffaef7fff5cfffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 209 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4172,4186),[92, 93, 97, 99, 115, 120, 124, 126, 193, 194, 195, 198]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffb1ffffffffffffffffaef7fff5cfffffffffffffffffffffff = some 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 209 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 209 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2515
