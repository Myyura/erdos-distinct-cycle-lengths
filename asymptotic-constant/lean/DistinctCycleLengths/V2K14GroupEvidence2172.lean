module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2172
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 300), (274, 275), (292, 294), (298, 300), (298, 300), (298, 300), (298, 300), (298, 300), (274, 275), (265, 266), (292, 294), (292, 294), (298, 300), (307, 309), (298, 300), (292, 294), (274, 275), (298, 300), (292, 294), (307, 309), (274, 275)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1442,1450),[15, 64]⟩,
  ⟨(1478,1488),[29, 82]⟩,
  ⟨(1496,1506),[121]⟩,
  ⟨(1508,1518),[111]⟩,
  ⟨(1728,1738),[3, 7, 16, 26, 35, 185]⟩,
  ⟨(1740,1750),[17, 109]⟩,
  ⟨(1776,1788),[11, 55]⟩,
  ⟨(2026,2038),[0, 5, 8, 19, 56, 69, 72, 94, 97, 110, 137, 144]⟩,
  ⟨(2038,2050),[1, 123]⟩,
  ⟨(2044,2056),[114, 126]⟩,
  ⟨(2276,2288),[23]⟩,
  ⟨(2324,2338),[14, 31, 37, 43, 46, 83, 89, 95, 116, 194]⟩,
  ⟨(2342,2356),[167]⟩,
  ⟨(2354,2368),[125]⟩,
  ⟨(2622,2638),[12, 13, 22, 25, 33, 36, 44, 60, 61, 66, 76, 85, 96, 107, 135, 140, 162, 184]⟩,
  ⟨(2640,2656),[118, 136]⟩,
  ⟨(2860,2876),[20]⟩,
  ⟨(2872,2888),[21, 51, 124, 190]⟩,
  ⟨(2908,2926),[30, 41, 87, 99, 138, 204]⟩,
  ⟨(2920,2938),[2, 27, 38, 48, 59, 63, 68, 70, 71, 79, 84, 92, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2926,2944),[115]⟩,
  ⟨(2938,2956),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3158,3176),[88, 101, 151, 154]⟩,
  ⟨(3170,3188),[18, 24, 28, 49, 91, 104, 117, 127, 131, 157]⟩,
  ⟨(3176,3194),[130]⟩,
  ⟨(3188,3206),[134]⟩,
  ⟨(3206,3226),[4, 42, 78, 108, 147, 189]⟩,
  ⟨(3218,3238),[9, 57, 120, 173]⟩,
  ⟨(3224,3244),[143, 188]⟩,
  ⟨(3236,3256),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3456,3476),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3468,3488),[10, 62, 73, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3504,3526),[34, 40, 52, 86, 93, 103, 106, 160]⟩,
  ⟨(3516,3538),[58, 164]⟩,
  ⟨(3534,3556),[146, 206]⟩,
  ⟨(3754,3776),[47, 100]⟩,
  ⟨(3766,3788),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3802,3826),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3814,3838),[65, 171]⟩,
  ⟨(3820,3844),[139, 149, 198, 202]⟩,
  ⟨(3832,3856),[169, 183]⟩,
  ⟨(4052,4076),[102, 141]⟩,
  ⟨(4064,4088),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4070,4094),[156, 199]⟩,
  ⟨(4082,4106),[159, 203]⟩,
  ⟨(4100,4126),[80, 90, 148, 170]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2172
