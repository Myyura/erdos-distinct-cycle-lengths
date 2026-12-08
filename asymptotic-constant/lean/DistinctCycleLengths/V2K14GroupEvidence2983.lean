module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2983
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 304), (276, 279), (294, 298), (300, 304), (300, 304), (300, 304), (300, 304), (300, 304), (276, 279), (267, 270), (294, 298), (294, 298), (300, 304), (308, 313), (300, 304), (294, 298), (276, 279), (300, 304), (294, 298), (308, 313), (276, 279)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1452,1470),[15, 64]⟩,
  ⟨(1488,1508),[29, 82]⟩,
  ⟨(1504,1526),[121]⟩,
  ⟨(1516,1538),[111]⟩,
  ⟨(1739,1762),[35, 185]⟩,
  ⟨(1740,1762),[3, 7, 16, 26]⟩,
  ⟨(1751,1774),[17, 109]⟩,
  ⟨(1788,1812),[11, 55]⟩,
  ⟨(2039,2066),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2040,2066),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2051,2078),[1, 123]⟩,
  ⟨(2056,2084),[114, 126]⟩,
  ⟨(2292,2320),[23]⟩,
  ⟨(2339,2370),[14, 31, 116, 194]⟩,
  ⟨(2340,2370),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2356,2388),[167]⟩,
  ⟨(2368,2400),[125]⟩,
  ⟨(2639,2674),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2640,2674),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2656,2692),[118, 136]⟩,
  ⟨(2880,2916),[20]⟩,
  ⟨(2891,2928),[21, 51, 124, 190]⟩,
  ⟨(2927,2966),[41, 87, 138, 204]⟩,
  ⟨(2928,2966),[30, 99]⟩,
  ⟨(2939,2978),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2940,2978),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2944,2984),[115]⟩,
  ⟨(2956,2996),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3179,3220),[88, 101, 151, 154]⟩,
  ⟨(3191,3232),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3192,3232),[49, 104]⟩,
  ⟨(3196,3238),[130]⟩,
  ⟨(3208,3250),[134]⟩,
  ⟨(3227,3270),[42, 108, 147, 189]⟩,
  ⟨(3228,3270),[4, 78]⟩,
  ⟨(3239,3282),[9, 57, 120, 173]⟩,
  ⟨(3244,3288),[143, 188]⟩,
  ⟨(3256,3300),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3479,3524),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3491,3536),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3492,3536),[73]⟩,
  ⟨(3527,3574),[93, 160]⟩,
  ⟨(3528,3574),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3539,3586),[58, 164]⟩,
  ⟨(3556,3604),[146, 206]⟩,
  ⟨(3780,3828),[47, 100]⟩,
  ⟨(3791,3840),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3827,3878),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3839,3890),[65, 171]⟩,
  ⟨(3844,3896),[139, 149, 198, 202]⟩,
  ⟨(3856,3908),[169, 183]⟩,
  ⟨(4079,4132),[102, 141]⟩,
  ⟨(4091,4144),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4096,4150),[156, 199]⟩,
  ⟨(4108,4162),[159, 203]⟩,
  ⟨(4127,4182),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2983
