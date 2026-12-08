module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1883
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 301), (293, 302), (292, 301), (292, 301), (293, 302), (292, 301), (292, 301), (292, 301), (292, 301), (293, 302), (292, 301), (292, 301), (292, 301), (293, 302), (292, 301), (292, 301), (292, 301), (293, 302), (292, 301), (292, 301), (292, 301)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1461,1506),[51, 57]⟩,
  ⟨(1462,1507),[3, 29, 115, 159]⟩,
  ⟨(1752,1806),[35, 77]⟩,
  ⟨(1753,1807),[14, 30, 107, 158]⟩,
  ⟨(1754,1808),[1, 7, 26]⟩,
  ⟨(2045,2108),[0, 2, 8, 17, 19, 27, 34, 44, 59, 64]⟩,
  ⟨(2046,2109),[5, 22, 31, 37, 108, 123, 157, 180]⟩,
  ⟨(2336,2408),[97]⟩,
  ⟨(2337,2409),[62, 84, 146, 187]⟩,
  ⟨(2338,2410),[33, 67, 119, 135, 162, 181]⟩,
  ⟨(2339,2411),[21, 54, 109, 165]⟩,
  ⟨(2629,2710),[88, 95]⟩,
  ⟨(2630,2711),[71, 73, 184, 202]⟩,
  ⟨(2631,2712),[10, 25, 111, 128, 134, 141, 182, 183]⟩,
  ⟨(2920,3010),[45, 58]⟩,
  ⟨(2921,3011),[6, 50, 126, 172]⟩,
  ⟨(2922,3012),[9, 18, 28, 41, 43, 52, 53, 60, 65, 75, 82]⟩,
  ⟨(2923,3013),[4, 11, 16, 23, 32, 38, 48, 55, 85, 90, 92, 114, 116, 132, 133, 138, 143, 151, 160, 166, 171, 177]⟩,
  ⟨(2924,3014),[161, 175, 176]⟩,
  ⟨(3213,3312),[36, 46, 76, 83, 87, 100]⟩,
  ⟨(3214,3313),[12, 15, 49, 56, 70, 78, 86, 91, 101, 105, 110, 125, 139, 140, 145, 147, 164, 173, 186, 196]⟩,
  ⟨(3215,3314),[42, 66, 112, 120, 136, 148, 163, 168, 169, 174, 189, 206]⟩,
  ⟨(3216,3315),[24, 39, 131, 178]⟩,
  ⟨(3504,3612),[20, 89]⟩,
  ⟨(3505,3613),[72, 195]⟩,
  ⟨(3506,3614),[47, 81, 94, 99, 113, 149, 201]⟩,
  ⟨(3507,3615),[13, 40, 69, 80, 124, 179, 185, 194]⟩,
  ⟨(3508,3616),[121, 127, 137, 153, 188, 205]⟩,
  ⟨(3797,3914),[98, 103]⟩,
  ⟨(3798,3915),[61, 63, 193, 197]⟩,
  ⟨(3799,3916),[93, 104, 118, 122, 150, 156, 198, 200]⟩,
  ⟨(3800,3917),[68, 79, 191, 203]⟩,
  ⟨(3801,3918),[117, 130, 142, 154, 190, 204]⟩,
  ⟨(4090,4216),[96]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f7efffffb7ff6fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4091,4217),[74, 102, 106, 144, 152, 192]⟩,
  ⟨(4092,4218),[129, 155, 167, 170, 199]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7f7efffffb7ff6fefffdfffffbbffffffbffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1883
