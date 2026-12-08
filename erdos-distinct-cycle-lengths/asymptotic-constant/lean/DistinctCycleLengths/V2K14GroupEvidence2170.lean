module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2170
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 299), (278, 275), (297, 294), (303, 299), (303, 299), (303, 299), (303, 299), (303, 299), (278, 275), (269, 266), (297, 294), (297, 294), (303, 299), (312, 308), (303, 299), (297, 294), (278, 275), (303, 299), (297, 294), (312, 308), (278, 275)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1447,1465),[15, 64]⟩,
  ⟨(1485,1503),[29, 82]⟩,
  ⟨(1503,1521),[121]⟩,
  ⟨(1513,1533),[111]⟩,
  ⟨(1736,1756),[3, 7, 16, 26, 35, 185]⟩,
  ⟨(1746,1768),[17, 109]⟩,
  ⟨(1784,1806),[11, 55]⟩,
  ⟨(2035,2059),[0, 5, 8, 19, 56, 69, 72, 94, 97, 110, 137, 144]⟩,
  ⟨(2045,2071),[1, 123]⟩,
  ⟨(2053,2077),[114, 126]⟩,
  ⟨(2286,2312),[23]⟩,
  ⟨(2334,2362),[14, 31, 37, 43, 46, 83, 89, 95, 116, 194]⟩,
  ⟨(2352,2380),[167]⟩,
  ⟨(2362,2392),[125]⟩,
  ⟨(2633,2665),[12, 13, 22, 25, 33, 36, 44, 60, 61, 66, 76, 85, 96, 107, 135, 140, 162, 184]⟩,
  ⟨(2651,2683),[118, 136]⟩,
  ⟨(2874,2906),[20]⟩,
  ⟨(2884,2918),[21, 51, 124, 190]⟩,
  ⟨(2922,2956),[30, 41, 87, 99, 138, 204]⟩,
  ⟨(2932,2968),[2, 27, 38, 48, 59, 63, 68, 70, 71, 79, 84, 92, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2940,2974),[115]⟩,
  ⟨(2950,2986),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3173,3209),[88, 101, 151, 154]⟩,
  ⟨(3183,3221),[18, 24, 28, 49, 91, 104, 117, 127, 131, 157]⟩,
  ⟨(3191,3227),[130]⟩,
  ⟨(3201,3239),[134]⟩,
  ⟨(3221,3259),[4, 42, 78, 108, 147, 189]⟩,
  ⟨(3231,3271),[9, 57, 120, 173]⟩,
  ⟨(3239,3277),[143, 188]⟩,
  ⟨(3249,3289),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3472,3512),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3482,3524),[10, 62, 73, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3520,3562),[34, 40, 52, 86, 93, 103, 106, 160]⟩,
  ⟨(3530,3574),[58, 164]⟩,
  ⟨(3548,3592),[146, 206]⟩,
  ⟨(3771,3815),[47, 100]⟩,
  ⟨(3781,3827),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3819,3865),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3829,3877),[65, 171]⟩,
  ⟨(3837,3883),[139, 149, 198, 202]⟩,
  ⟨(3847,3895),[169, 183]⟩,
  ⟨(4070,4118),[102, 141]⟩,
  ⟨(4080,4130),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4088,4136),[156, 199]⟩,
  ⟨(4098,4148),[159, 203]⟩,
  ⟨(4118,4168),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2170
