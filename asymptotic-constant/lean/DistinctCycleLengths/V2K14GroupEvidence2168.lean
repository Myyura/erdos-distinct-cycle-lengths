module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2168
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 300), (274, 275), (293, 294), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (274, 275), (265, 266), (293, 294), (293, 294), (299, 300), (308, 309), (299, 300), (293, 294), (274, 275), (299, 300), (293, 294), (308, 309), (274, 275)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1445,1450),[15, 64]⟩,
  ⟨(1483,1488),[29, 82]⟩,
  ⟨(1501,1506),[121]⟩,
  ⟨(1513,1518),[111]⟩,
  ⟨(1732,1738),[3, 7, 16, 26, 35, 185]⟩,
  ⟨(1744,1750),[17, 109]⟩,
  ⟨(1782,1788),[11, 55]⟩,
  ⟨(2031,2038),[0, 5, 8, 19, 56, 69, 72, 94, 97, 110, 137, 144]⟩,
  ⟨(2043,2050),[1, 123]⟩,
  ⟨(2049,2056),[114, 126]⟩,
  ⟨(2280,2288),[23]⟩,
  ⟨(2330,2338),[14, 31, 37, 43, 46, 83, 89, 95, 116, 194]⟩,
  ⟨(2348,2356),[167]⟩,
  ⟨(2360,2368),[125]⟩,
  ⟨(2629,2638),[12, 13, 22, 25, 33, 36, 44, 60, 61, 66, 76, 85, 96, 107, 135, 140, 162, 184]⟩,
  ⟨(2647,2656),[118, 136]⟩,
  ⟨(2866,2876),[20]⟩,
  ⟨(2878,2888),[21, 51, 124, 190]⟩,
  ⟨(2916,2926),[30, 41, 87, 99, 138, 204]⟩,
  ⟨(2928,2938),[2, 27, 38, 48, 59, 63, 68, 70, 71, 79, 84, 92, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2934,2944),[115]⟩,
  ⟨(2946,2956),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3165,3176),[88, 101, 151, 154]⟩,
  ⟨(3177,3188),[18, 24, 28, 49, 91, 104, 117, 127, 131, 157]⟩,
  ⟨(3183,3194),[130]⟩,
  ⟨(3195,3206),[134]⟩,
  ⟨(3215,3226),[4, 42, 78, 108, 147, 189]⟩,
  ⟨(3227,3238),[9, 57, 120, 173]⟩,
  ⟨(3233,3244),[143, 188]⟩,
  ⟨(3245,3256),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3464,3476),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3476,3488),[10, 62, 73, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3514,3526),[34, 40, 52, 86, 93, 103, 106, 160]⟩,
  ⟨(3526,3538),[58, 164]⟩,
  ⟨(3544,3556),[146, 206]⟩,
  ⟨(3763,3776),[47, 100]⟩,
  ⟨(3775,3788),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3813,3826),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3825,3838),[65, 171]⟩,
  ⟨(3831,3844),[139, 149, 198, 202]⟩,
  ⟨(3843,3856),[169, 183]⟩,
  ⟨(4062,4076),[102, 141]⟩,
  ⟨(4074,4088),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4080,4094),[156, 199]⟩,
  ⟨(4092,4106),[159, 203]⟩,
  ⟨(4112,4126),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2168
