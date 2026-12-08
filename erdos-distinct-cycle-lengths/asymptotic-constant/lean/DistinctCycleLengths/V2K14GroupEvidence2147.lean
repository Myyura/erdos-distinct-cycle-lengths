module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2147
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 299), (275, 275), (294, 293), (300, 299), (300, 299), (300, 299), (300, 299), (300, 299), (275, 275), (266, 266), (294, 293), (294, 293), (300, 299), (308, 308), (300, 299), (294, 293), (275, 275), (300, 299), (294, 293), (308, 308), (275, 275)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1447,1450),[15, 64]⟩,
  ⟨(1483,1488),[29, 82]⟩,
  ⟨(1501,1504),[121]⟩,
  ⟨(1513,1516),[111]⟩,
  ⟨(1734,1737),[35, 185]⟩,
  ⟨(1734,1738),[3, 7, 16, 26]⟩,
  ⟨(1746,1749),[17, 109]⟩,
  ⟨(1782,1788),[11, 55]⟩,
  ⟨(2033,2037),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2033,2038),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2045,2049),[1, 123]⟩,
  ⟨(2051,2054),[114, 126]⟩,
  ⟨(2284,2288),[23]⟩,
  ⟨(2332,2337),[14, 31, 116, 194]⟩,
  ⟨(2332,2338),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2350,2354),[167]⟩,
  ⟨(2362,2366),[125]⟩,
  ⟨(2631,2637),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2631,2638),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2649,2654),[118, 136]⟩,
  ⟨(2870,2876),[20]⟩,
  ⟨(2882,2887),[21, 51, 124, 190]⟩,
  ⟨(2918,2925),[41, 87, 138, 204]⟩,
  ⟨(2918,2926),[30, 99]⟩,
  ⟨(2930,2937),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2930,2938),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2936,2942),[115]⟩,
  ⟨(2948,2954),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3169,3175),[88, 101, 151, 154]⟩,
  ⟨(3181,3187),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3181,3188),[49, 104]⟩,
  ⟨(3187,3192),[130]⟩,
  ⟨(3199,3204),[134]⟩,
  ⟨(3217,3225),[42, 108, 147, 189]⟩,
  ⟨(3217,3226),[4, 78]⟩,
  ⟨(3229,3237),[9, 57, 120, 173]⟩,
  ⟨(3235,3242),[143, 188]⟩,
  ⟨(3247,3254),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3468,3475),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3480,3487),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3480,3488),[73]⟩,
  ⟨(3516,3525),[93, 160]⟩,
  ⟨(3516,3526),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3528,3537),[58, 164]⟩,
  ⟨(3546,3554),[146, 206]⟩,
  ⟨(3767,3776),[47, 100]⟩,
  ⟨(3779,3787),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3815,3825),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3827,3837),[65, 171]⟩,
  ⟨(3833,3842),[139, 149, 198, 202]⟩,
  ⟨(3845,3854),[169, 183]⟩,
  ⟨(4066,4075),[102, 141]⟩,
  ⟨(4078,4087),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4084,4092),[156, 199]⟩,
  ⟨(4096,4104),[159, 203]⟩,
  ⟨(4114,4125),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2147
