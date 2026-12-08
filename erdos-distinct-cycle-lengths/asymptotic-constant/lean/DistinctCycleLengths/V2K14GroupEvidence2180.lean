module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2180
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (301, 301), (298, 299), (296, 297), (299, 300), (298, 299), (298, 299), (299, 300), (296, 297), (301, 301), (301, 301), (299, 300), (301, 301), (299, 300), (299, 300), (299, 300), (301, 301), (301, 301), (296, 297), (301, 301), (296, 297)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1491,1495),[3, 115]⟩,
  ⟨(1495,1499),[29, 57]⟩,
  ⟨(1501,1503),[51, 159]⟩,
  ⟨(1791,1796),[14, 35, 107, 158]⟩,
  ⟨(1792,1796),[30, 77]⟩,
  ⟨(1795,1798),[1, 7]⟩,
  ⟨(1796,1798),[26]⟩,
  ⟨(2086,2091),[8, 17]⟩,
  ⟨(2091,2095),[0, 19]⟩,
  ⟨(2092,2097),[5, 31, 37, 44, 59, 64, 108, 157]⟩,
  ⟨(2093,2097),[22, 34, 123, 180]⟩,
  ⟨(2096,2099),[2, 27]⟩,
  ⟨(2388,2394),[33, 165]⟩,
  ⟨(2388,2396),[84]⟩,
  ⟨(2389,2396),[62, 97, 135, 181]⟩,
  ⟨(2390,2396),[119, 146, 162, 187]⟩,
  ⟨(2394,2398),[54, 67]⟩,
  ⟨(2398,2402),[21, 109]⟩,
  ⟨(2690,2697),[71, 88, 111, 128, 134, 182, 184, 202]⟩,
  ⟨(2691,2697),[73, 95, 141, 183]⟩,
  ⟨(2693,2697),[10, 25]⟩,
  ⟨(2984,2992),[50, 58]⟩,
  ⟨(2985,2992),[6, 11, 38, 41, 45, 48, 65, 75, 126, 132, 166, 172]⟩,
  ⟨(2988,2994),[9]⟩,
  ⟨(2989,2994),[18, 28]⟩,
  ⟨(2990,2996),[4, 16, 43, 52, 114, 133, 160, 171]⟩,
  ⟨(2991,2998),[85, 90, 138, 151, 161, 175]⟩,
  ⟨(2992,2998),[92, 143, 176]⟩,
  ⟨(2995,3000),[23, 32, 53, 55, 60, 82, 116, 177]⟩,
  ⟨(3281,3291),[87, 189]⟩,
  ⟨(3282,3291),[91, 101, 139, 168]⟩,
  ⟨(3283,3291),[70, 148]⟩,
  ⟨(3285,3293),[12, 46, 110, 164]⟩,
  ⟨(3286,3293),[15, 36, 42, 49, 56, 76, 83, 125, 173, 178]⟩,
  ⟨(3287,3295),[112, 120, 140, 145, 163, 169, 186, 196]⟩,
  ⟨(3291,3297),[39, 66]⟩,
  ⟨(3291,3299),[78, 136]⟩,
  ⟨(3292,3299),[86, 105, 147, 174]⟩,
  ⟨(3293,3299),[100, 206]⟩,
  ⟨(3296,3301),[24, 131]⟩,
  ⟨(3580,3588),[20]⟩,
  ⟨(3582,3590),[13, 124]⟩,
  ⟨(3582,3592),[113, 195]⟩,
  ⟨(3583,3592),[72, 89, 94, 149, 185, 194, 201, 205]⟩,
  ⟨(3586,3594),[40, 81]⟩,
  ⟨(3588,3596),[69, 99, 137, 188]⟩,
  ⟨(3592,3598),[47, 179]⟩,
  ⟨(3593,3600),[80, 121, 127, 153]⟩,
  ⟨(3883,3893),[61, 103, 156, 198]⟩,
  ⟨(3884,3893),[63, 68, 93, 98, 118, 122, 150, 154, 190, 193, 197, 200]⟩,
  ⟨(3889,3897),[117, 130, 191, 203]⟩,
  ⟨(3894,3901),[79, 104, 142, 204]⟩,
  ⟨(4174,4186),[192]⟩,
  ⟨(4180,4190),[96, 199]⟩,
  ⟨(4184,4194),[152, 167]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffbfff7fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4185,4194),[102, 106, 144, 170]⟩,
  ⟨(4190,4198),[74, 155]⟩,
  ⟨(4194,4202),[129]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7ffffffffbfff7fefffdfffffbbffffffbffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2180
