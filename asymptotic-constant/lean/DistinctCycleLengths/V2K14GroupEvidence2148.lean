module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2148
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 298), (275, 274), (294, 293), (300, 298), (300, 298), (300, 298), (300, 298), (300, 298), (275, 274), (266, 266), (294, 293), (294, 293), (300, 298), (308, 308), (300, 298), (294, 293), (275, 274), (300, 298), (294, 293), (308, 308), (275, 274)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1442,1450),[15, 64]⟩,
  ⟨(1480,1488),[29, 82]⟩,
  ⟨(1500,1504),[121]⟩,
  ⟨(1510,1516),[111]⟩,
  ⟨(1730,1738),[3, 7, 16, 26]⟩,
  ⟨(1732,1737),[35, 185]⟩,
  ⟨(1742,1749),[17, 109]⟩,
  ⟨(1778,1788),[11, 55]⟩,
  ⟨(2028,2038),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2030,2037),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2040,2049),[1, 123]⟩,
  ⟨(2048,2054),[114, 126]⟩,
  ⟨(2278,2288),[23]⟩,
  ⟨(2326,2338),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2328,2337),[14, 31, 116, 194]⟩,
  ⟨(2346,2354),[167]⟩,
  ⟨(2356,2366),[125]⟩,
  ⟨(2624,2638),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2626,2637),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2644,2654),[118, 136]⟩,
  ⟨(2864,2876),[20]⟩,
  ⟨(2876,2887),[21, 51, 124, 190]⟩,
  ⟨(2912,2926),[30, 99]⟩,
  ⟨(2914,2925),[41, 87, 138, 204]⟩,
  ⟨(2922,2938),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2924,2937),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2932,2942),[115]⟩,
  ⟨(2942,2954),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3164,3175),[88, 101, 151, 154]⟩,
  ⟨(3172,3188),[49, 104]⟩,
  ⟨(3174,3187),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3182,3192),[130]⟩,
  ⟨(3192,3204),[134]⟩,
  ⟨(3210,3226),[4, 78]⟩,
  ⟨(3212,3225),[42, 108, 147, 189]⟩,
  ⟨(3222,3237),[9, 57, 120, 173]⟩,
  ⟨(3230,3242),[143, 188]⟩,
  ⟨(3240,3254),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3462,3475),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3470,3488),[73]⟩,
  ⟨(3472,3487),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3508,3526),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3510,3525),[93, 160]⟩,
  ⟨(3520,3537),[58, 164]⟩,
  ⟨(3538,3554),[146, 206]⟩,
  ⟨(3758,3776),[47, 100]⟩,
  ⟨(3770,3787),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3808,3825),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3818,3837),[65, 171]⟩,
  ⟨(3826,3842),[139, 149, 198, 202]⟩,
  ⟨(3836,3854),[169, 183]⟩,
  ⟨(4058,4075),[102, 141]⟩,
  ⟨(4068,4087),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4076,4092),[156, 199]⟩,
  ⟨(4086,4104),[159, 203]⟩,
  ⟨(4106,4125),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2148
