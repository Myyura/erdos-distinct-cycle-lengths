module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1892
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 306), (278, 282), (297, 301), (303, 306), (303, 306), (303, 306), (303, 306), (303, 306), (278, 282), (269, 273), (297, 301), (297, 301), (303, 306), (312, 316), (303, 306), (297, 301), (278, 282), (303, 306), (297, 301), (312, 316), (278, 282)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1465,1482),[15, 64]⟩,
  ⟨(1503,1520),[29, 82]⟩,
  ⟨(1521,1540),[121]⟩,
  ⟨(1533,1550),[111]⟩,
  ⟨(1756,1778),[3, 7, 16, 26]⟩,
  ⟨(1756,1779),[35, 185]⟩,
  ⟨(1768,1789),[17, 109]⟩,
  ⟨(1806,1826),[11, 55]⟩,
  ⟨(2059,2084),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2059,2085),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2071,2095),[1, 123]⟩,
  ⟨(2077,2104),[114, 126]⟩,
  ⟨(2312,2342),[23]⟩,
  ⟨(2362,2390),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2362,2391),[14, 31, 116, 194]⟩,
  ⟨(2380,2410),[167]⟩,
  ⟨(2392,2420),[125]⟩,
  ⟨(2665,2696),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2665,2697),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2683,2716),[118, 136]⟩,
  ⟨(2906,2944),[20]⟩,
  ⟨(2918,2955),[21, 51, 124, 190]⟩,
  ⟨(2956,2992),[30, 99]⟩,
  ⟨(2956,2993),[41, 87, 138, 204]⟩,
  ⟨(2968,3002),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2968,3003),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2974,3012),[115]⟩,
  ⟨(2986,3022),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3209,3251),[88, 101, 151, 154]⟩,
  ⟨(3221,3260),[49, 104]⟩,
  ⟨(3221,3261),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3227,3270),[130]⟩,
  ⟨(3239,3280),[134]⟩,
  ⟨(3259,3298),[4, 78]⟩,
  ⟨(3259,3299),[42, 108, 147, 189]⟩,
  ⟨(3271,3309),[9, 57, 120, 173]⟩,
  ⟨(3277,3318),[143, 188]⟩,
  ⟨(3289,3328),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3512,3557),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3524,3566),[73]⟩,
  ⟨(3524,3567),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3562,3604),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3562,3605),[93, 160]⟩,
  ⟨(3574,3615),[58, 164]⟩,
  ⟨(3592,3634),[146, 206]⟩,
  ⟨(3815,3862),[47, 100]⟩,
  ⟨(3827,3873),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3865,3911),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3877,3921),[65, 171]⟩,
  ⟨(3883,3930),[139, 149, 198, 202]⟩,
  ⟨(3895,3940),[169, 183]⟩,
  ⟨(4118,4169),[102, 141]⟩,
  ⟨(4130,4179),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4136,4188),[156, 199]⟩,
  ⟨(4148,4198),[159, 203]⟩,
  ⟨(4168,4217),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1892
