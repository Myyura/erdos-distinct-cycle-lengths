module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2544
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (250, 251)]
def word : Nat → Nat := fun i => (masks1_63[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1442,1447),[80]⟩,
  ⟨(1490,1495),[1, 2, 6, 29, 176]⟩,
  ⟨(1740,1746),[0, 11, 138]⟩,
  ⟨(1788,1794),[14, 20, 52, 99, 105, 115]⟩,
  ⟨(2038,2045),[3, 7, 13, 23, 30, 98, 110]⟩,
  ⟨(2086,2093),[16, 18, 22, 72, 79, 107, 109, 113, 122, 143, 164]⟩,
  ⟨(2336,2344),[31, 53, 82, 96, 150]⟩,
  ⟨(2384,2392),[4, 8, 10, 33, 64, 85, 141, 160, 175, 196]⟩,
  ⟨(2634,2643),[38, 92, 123, 134, 140]⟩,
  ⟨(2682,2691),[12, 54, 58, 66, 87, 91, 101, 133, 162]⟩,
  ⟨(2932,2942),[5, 9, 15, 21, 25, 27, 34, 40, 46, 71, 94, 100, 106, 112, 116, 118, 136, 171, 182, 186, 197]⟩,
  ⟨(2980,2990),[24, 26, 45, 62, 70, 74, 81, 89, 93, 111, 117, 120, 125, 128, 130, 135, 137, 149, 166, 170, 185]⟩,
  ⟨(3230,3241),[17, 19, 28, 32, 41, 44, 55, 59, 69, 73, 84, 88, 103, 108, 114, 119, 144, 148, 153, 165, 169, 200, 204]⟩,
  ⟨(3278,3289),[35, 37, 63, 68, 86, 97, 124, 127, 132, 145, 156, 157, 168, 177, 179, 183, 190, 194, 202]⟩,
  ⟨(3528,3540),[42, 43, 65, 76, 90, 121, 126, 129, 131, 142, 146, 161, 172, 199, 206]⟩,
  ⟨(3576,3588),[39, 56, 60, 95, 104, 154, 158, 181, 184, 189]⟩,
  ⟨(3826,3839),[36, 48, 50, 67, 78, 102, 163, 174, 178, 180, 188, 192, 195, 203]⟩,
  ⟨(3874,3887),[47, 49, 77, 83, 139, 147, 152, 173, 187, 191]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x5dbdffffff7f777ffffffffffffffffff7ffddf7ffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4124,4138),[51, 57, 61, 75, 155, 159, 167, 201]⟩,
  ⟨(4172,4186),[151, 193, 198, 205]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x5dbdffffff7f777ffffffffffffffffff7ffddf7ffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2544
