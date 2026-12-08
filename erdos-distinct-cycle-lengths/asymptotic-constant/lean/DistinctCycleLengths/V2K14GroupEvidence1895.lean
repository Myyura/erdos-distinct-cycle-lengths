module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1895
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 300), (301, 302), (299, 300), (297, 298), (300, 301), (299, 300), (299, 300), (300, 301), (297, 298), (301, 302), (301, 302), (300, 301), (301, 302), (300, 301), (300, 301), (300, 301), (301, 302), (301, 302), (297, 298), (301, 302), (297, 298)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1495,1500),[3, 115]⟩,
  ⟨(1499,1504),[29, 57]⟩,
  ⟨(1503,1508),[51, 159]⟩,
  ⟨(1796,1802),[14, 30, 35, 77, 107, 158]⟩,
  ⟨(1798,1804),[1, 7, 26]⟩,
  ⟨(2091,2098),[8, 17]⟩,
  ⟨(2095,2102),[0, 19]⟩,
  ⟨(2097,2104),[5, 22, 31, 34, 37, 44, 59, 64, 108, 123, 157, 180]⟩,
  ⟨(2099,2106),[2, 27]⟩,
  ⟨(2394,2402),[33, 165]⟩,
  ⟨(2396,2404),[62, 84, 97, 119, 135, 146, 162, 181, 187]⟩,
  ⟨(2398,2406),[54, 67]⟩,
  ⟨(2402,2410),[21, 109]⟩,
  ⟨(2697,2706),[10, 25, 71, 73, 88, 95, 111, 128, 134, 141, 182, 183, 184, 202]⟩,
  ⟨(2992,3002),[6, 11, 38, 41, 45, 48, 50, 58, 65, 75, 126, 132, 166, 172]⟩,
  ⟨(2994,3004),[9, 18, 28]⟩,
  ⟨(2996,3006),[4, 16, 43, 52, 114, 133, 160, 171]⟩,
  ⟨(2998,3008),[85, 90, 92, 138, 143, 151, 161, 175, 176]⟩,
  ⟨(3000,3010),[23, 32, 53, 55, 60, 82, 116, 177]⟩,
  ⟨(3291,3302),[70, 87, 91, 101, 139, 148, 168, 189]⟩,
  ⟨(3293,3304),[12, 15, 36, 42, 46, 49, 56, 76, 83, 110, 125, 164, 173, 178]⟩,
  ⟨(3295,3306),[112, 120, 140, 145, 163, 169, 186, 196]⟩,
  ⟨(3297,3308),[39, 66]⟩,
  ⟨(3299,3310),[78, 86, 100, 105, 136, 147, 174, 206]⟩,
  ⟨(3301,3312),[24, 131]⟩,
  ⟨(3588,3600),[20]⟩,
  ⟨(3590,3602),[13, 124]⟩,
  ⟨(3592,3604),[72, 89, 94, 113, 149, 185, 194, 195, 201, 205]⟩,
  ⟨(3594,3606),[40, 81]⟩,
  ⟨(3596,3608),[69, 99, 137, 188]⟩,
  ⟨(3598,3610),[47, 179]⟩,
  ⟨(3600,3612),[80, 121, 127, 153]⟩,
  ⟨(3893,3906),[61, 63, 68, 93, 98, 103, 118, 122, 150, 154, 156, 190, 193, 197, 198, 200]⟩,
  ⟨(3897,3910),[117, 130, 191, 203]⟩,
  ⟨(3901,3914),[79, 104, 142, 204]⟩,
  ⟨(4186,4200),[192]⟩,
  ⟨(4190,4204),[96, 199]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffb7ff6fefffdfffffbbffffffbffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4194,4208),[102, 106, 144, 152, 167, 170]⟩,
  ⟨(4198,4212),[74, 155]⟩,
  ⟨(4202,4216),[129]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1895
