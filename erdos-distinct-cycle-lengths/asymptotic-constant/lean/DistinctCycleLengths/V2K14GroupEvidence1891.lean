module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1891
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 304), (278, 279), (296, 298), (302, 304), (302, 304), (302, 304), (302, 304), (302, 304), (278, 279), (268, 270), (296, 298), (296, 298), (302, 304), (311, 313), (302, 304), (296, 298), (278, 279), (302, 304), (296, 298), (311, 313), (278, 279)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1462,1470),[15, 64]⟩,
  ⟨(1498,1508),[29, 82]⟩,
  ⟨(1516,1526),[121]⟩,
  ⟨(1528,1538),[111]⟩,
  ⟨(1751,1762),[35, 185]⟩,
  ⟨(1752,1762),[3, 7, 16, 26]⟩,
  ⟨(1763,1774),[17, 109]⟩,
  ⟨(1800,1812),[11, 55]⟩,
  ⟨(2053,2066),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2054,2066),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2065,2078),[1, 123]⟩,
  ⟨(2072,2084),[114, 126]⟩,
  ⟨(2308,2320),[23]⟩,
  ⟨(2355,2370),[14, 31, 116, 194]⟩,
  ⟨(2356,2370),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2374,2388),[167]⟩,
  ⟨(2386,2400),[125]⟩,
  ⟨(2657,2674),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2658,2674),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2676,2692),[118, 136]⟩,
  ⟨(2900,2916),[20]⟩,
  ⟨(2911,2928),[21, 51, 124, 190]⟩,
  ⟨(2947,2966),[41, 87, 138, 204]⟩,
  ⟨(2948,2966),[30, 99]⟩,
  ⟨(2959,2978),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2960,2978),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2966,2984),[115]⟩,
  ⟨(2978,2996),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3201,3220),[88, 101, 151, 154]⟩,
  ⟨(3213,3232),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3214,3232),[49, 104]⟩,
  ⟨(3220,3238),[130]⟩,
  ⟨(3232,3250),[134]⟩,
  ⟨(3249,3270),[42, 108, 147, 189]⟩,
  ⟨(3250,3270),[4, 78]⟩,
  ⟨(3261,3282),[9, 57, 120, 173]⟩,
  ⟨(3268,3288),[143, 188]⟩,
  ⟨(3280,3300),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3503,3524),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3515,3536),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3516,3536),[73]⟩,
  ⟨(3551,3574),[93, 160]⟩,
  ⟨(3552,3574),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3563,3586),[58, 164]⟩,
  ⟨(3582,3604),[146, 206]⟩,
  ⟨(3806,3828),[47, 100]⟩,
  ⟨(3817,3840),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3853,3878),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3865,3890),[65, 171]⟩,
  ⟨(3872,3896),[139, 149, 198, 202]⟩,
  ⟨(3884,3908),[169, 183]⟩,
  ⟨(4107,4132),[102, 141]⟩,
  ⟨(4119,4144),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4126,4150),[156, 199]⟩,
  ⟨(4138,4162),[159, 203]⟩,
  ⟨(4155,4182),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1891
