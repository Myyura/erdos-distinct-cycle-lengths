module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3023
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299)]
def word : Nat → Nat := fun i => (masks1_44[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1490,1495),[12, 15, 25, 29, 55, 158]⟩,
  ⟨(1788,1794),[0, 1, 7, 19, 40, 60, 105, 145, 182]⟩,
  ⟨(2086,2093),[3, 4, 11, 13, 17, 23, 31, 32, 45, 56, 62, 109, 119, 131, 133, 141, 157, 193]⟩,
  ⟨(2384,2392),[2, 9, 20, 22, 42, 51, 67, 69, 70, 71, 106, 166, 180, 181, 198]⟩,
  ⟨(2682,2691),[14, 16, 24, 30, 37, 57, 73, 81, 93, 116, 159, 173, 194, 200]⟩,
  ⟨(2980,2990),[8, 21, 26, 27, 28, 33, 34, 39, 41, 43, 44, 49, 50, 59, 66, 68, 76, 82, 83, 84, 89, 107, 112, 113, 114, 123, 129, 135, 138, 143, 144, 146, 151, 153, 160, 161, 167, 169, 170, 176, 183, 188]⟩,
  ⟨(3278,3289),[5, 6, 18, 38, 46, 47, 48, 53, 58, 63, 64, 65, 75, 78, 79, 86, 91, 92, 94, 110, 117, 120, 121, 122, 126, 132, 134, 139, 148, 149, 155, 164, 172, 174, 185, 186, 190, 191, 192, 195, 202, 203]⟩,
  ⟨(3576,3588),[10, 35, 52, 61, 72, 77, 88, 96, 102, 104, 108, 124, 125, 128, 136, 137, 142, 147, 168, 171, 187, 189, 197, 199, 205]⟩,
  ⟨(3874,3887),[36, 54, 74, 80, 85, 90, 95, 99, 100, 101, 111, 118, 127, 140, 150, 156, 165, 175, 177, 178, 179, 184, 196, 201]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x2ffffffffff3fafffffbfff7ff79ff7fffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4172,4186),[87, 97, 98, 103, 115, 130, 152, 154, 162, 163, 204, 206]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x2ffffffffff3fafffffbfff7ff79ff7fffffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3023
