module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2169
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 300), (273, 275), (292, 294), (298, 300), (298, 300), (298, 300), (298, 300), (298, 300), (273, 275), (264, 266), (292, 294), (292, 294), (298, 300), (307, 309), (298, 300), (292, 294), (273, 275), (298, 300), (292, 294), (307, 309), (273, 275)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1440,1450),[15, 64]⟩,
  ⟨(1478,1488),[29, 82]⟩,
  ⟨(1496,1506),[121]⟩,
  ⟨(1508,1518),[111]⟩,
  ⟨(1726,1738),[3, 7, 16, 26, 35, 185]⟩,
  ⟨(1738,1750),[17, 109]⟩,
  ⟨(1776,1788),[11, 55]⟩,
  ⟨(2024,2038),[0, 5, 8, 19, 56, 69, 72, 94, 97, 110, 137, 144]⟩,
  ⟨(2036,2050),[1, 123]⟩,
  ⟨(2042,2056),[114, 126]⟩,
  ⟨(2272,2288),[23]⟩,
  ⟨(2322,2338),[14, 31, 37, 43, 46, 83, 89, 95, 116, 194]⟩,
  ⟨(2340,2356),[167]⟩,
  ⟨(2352,2368),[125]⟩,
  ⟨(2620,2638),[12, 13, 22, 25, 33, 36, 44, 60, 61, 66, 76, 85, 96, 107, 135, 140, 162, 184]⟩,
  ⟨(2638,2656),[118, 136]⟩,
  ⟨(2856,2876),[20]⟩,
  ⟨(2868,2888),[21, 51, 124, 190]⟩,
  ⟨(2906,2926),[30, 41, 87, 99, 138, 204]⟩,
  ⟨(2918,2938),[2, 27, 38, 48, 59, 63, 68, 70, 71, 79, 84, 92, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2924,2944),[115]⟩,
  ⟨(2936,2956),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3154,3176),[88, 101, 151, 154]⟩,
  ⟨(3166,3188),[18, 24, 28, 49, 91, 104, 117, 127, 131, 157]⟩,
  ⟨(3172,3194),[130]⟩,
  ⟨(3184,3206),[134]⟩,
  ⟨(3204,3226),[4, 42, 78, 108, 147, 189]⟩,
  ⟨(3216,3238),[9, 57, 120, 173]⟩,
  ⟨(3222,3244),[143, 188]⟩,
  ⟨(3234,3256),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3452,3476),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3464,3488),[10, 62, 73, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3502,3526),[34, 40, 52, 86, 93, 103, 106, 160]⟩,
  ⟨(3514,3538),[58, 164]⟩,
  ⟨(3532,3556),[146, 206]⟩,
  ⟨(3750,3776),[47, 100]⟩,
  ⟨(3762,3788),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3800,3826),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3812,3838),[65, 171]⟩,
  ⟨(3818,3844),[139, 149, 198, 202]⟩,
  ⟨(3830,3856),[169, 183]⟩,
  ⟨(4048,4076),[102, 141]⟩,
  ⟨(4060,4088),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4066,4094),[156, 199]⟩,
  ⟨(4078,4106),[159, 203]⟩,
  ⟨(4098,4126),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2169
