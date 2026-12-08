module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1894
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (300, 301), (298, 299), (296, 297), (299, 300), (298, 299), (298, 299), (299, 300), (296, 297), (300, 301), (300, 301), (299, 300), (300, 301), (299, 300), (299, 300), (299, 300), (300, 301), (300, 301), (296, 297), (300, 301), (296, 297)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1490,1495),[3, 115]⟩,
  ⟨(1494,1499),[29, 57]⟩,
  ⟨(1498,1503),[51, 159]⟩,
  ⟨(1790,1796),[14, 30, 35, 77, 107, 158]⟩,
  ⟨(1792,1798),[1, 7, 26]⟩,
  ⟨(2084,2091),[8, 17]⟩,
  ⟨(2088,2095),[0, 19]⟩,
  ⟨(2090,2097),[5, 22, 31, 34, 37, 44, 59, 64, 108, 123, 157, 180]⟩,
  ⟨(2092,2099),[2, 27]⟩,
  ⟨(2386,2394),[33, 165]⟩,
  ⟨(2388,2396),[62, 84, 97, 119, 135, 146, 162, 181, 187]⟩,
  ⟨(2390,2398),[54, 67]⟩,
  ⟨(2394,2402),[21, 109]⟩,
  ⟨(2688,2697),[10, 25, 71, 73, 88, 95, 111, 128, 134, 141, 182, 183, 184, 202]⟩,
  ⟨(2982,2992),[6, 11, 38, 41, 45, 48, 50, 58, 65, 75, 126, 132, 166, 172]⟩,
  ⟨(2984,2994),[9, 18, 28]⟩,
  ⟨(2986,2996),[4, 16, 43, 52, 114, 133, 160, 171]⟩,
  ⟨(2988,2998),[85, 90, 92, 138, 143, 151, 161, 175, 176]⟩,
  ⟨(2990,3000),[23, 32, 53, 55, 60, 82, 116, 177]⟩,
  ⟨(3280,3291),[70, 87, 91, 101, 139, 148, 168, 189]⟩,
  ⟨(3282,3293),[12, 15, 36, 42, 46, 49, 56, 76, 83, 110, 125, 164, 173, 178]⟩,
  ⟨(3284,3295),[112, 120, 140, 145, 163, 169, 186, 196]⟩,
  ⟨(3286,3297),[39, 66]⟩,
  ⟨(3288,3299),[78, 86, 100, 105, 136, 147, 174, 206]⟩,
  ⟨(3290,3301),[24, 131]⟩,
  ⟨(3576,3588),[20]⟩,
  ⟨(3578,3590),[13, 124]⟩,
  ⟨(3580,3592),[72, 89, 94, 113, 149, 185, 194, 195, 201, 205]⟩,
  ⟨(3582,3594),[40, 81]⟩,
  ⟨(3584,3596),[69, 99, 137, 188]⟩,
  ⟨(3586,3598),[47, 179]⟩,
  ⟨(3588,3600),[80, 121, 127, 153]⟩,
  ⟨(3880,3893),[61, 63, 68, 93, 98, 103, 118, 122, 150, 154, 156, 190, 193, 197, 198, 200]⟩,
  ⟨(3884,3897),[117, 130, 191, 203]⟩,
  ⟨(3888,3901),[79, 104, 142, 204]⟩,
  ⟨(4172,4186),[192]⟩,
  ⟨(4176,4190),[96, 199]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffb7ff6fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4180,4194),[102, 106, 144, 152, 167, 170]⟩,
  ⟨(4184,4198),[74, 155]⟩,
  ⟨(4188,4202),[129]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7ffffffffb7ff6fefffdfffffbbffffffbffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1894
