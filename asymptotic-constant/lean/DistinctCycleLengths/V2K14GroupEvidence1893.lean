module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1893
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 305), (278, 281), (296, 300), (302, 305), (302, 305), (302, 305), (302, 305), (302, 305), (278, 281), (268, 272), (296, 300), (296, 300), (302, 305), (311, 315), (302, 305), (296, 300), (278, 281), (302, 305), (296, 300), (311, 315), (278, 281)]
def word : Nat → Nat := fun i => (masks1_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1462,1477),[15, 64]⟩,
  ⟨(1498,1515),[29, 82]⟩,
  ⟨(1516,1535),[121]⟩,
  ⟨(1528,1545),[111]⟩,
  ⟨(1751,1773),[35, 185]⟩,
  ⟨(1752,1772),[3, 7, 16, 26]⟩,
  ⟨(1763,1783),[17, 109]⟩,
  ⟨(1800,1820),[11, 55]⟩,
  ⟨(2053,2078),[5, 94, 97, 110, 137, 144]⟩,
  ⟨(2054,2077),[0, 8, 19, 56, 69, 72]⟩,
  ⟨(2065,2088),[1, 123]⟩,
  ⟨(2072,2097),[114, 126]⟩,
  ⟨(2308,2334),[23]⟩,
  ⟨(2355,2383),[14, 31, 116, 194]⟩,
  ⟨(2356,2382),[37, 43, 46, 83, 89, 95]⟩,
  ⟨(2374,2402),[167]⟩,
  ⟨(2386,2412),[125]⟩,
  ⟨(2657,2688),[13, 44, 61, 85, 135, 140, 162, 184]⟩,
  ⟨(2658,2687),[12, 22, 25, 33, 36, 60, 66, 76, 96, 107]⟩,
  ⟨(2676,2707),[118, 136]⟩,
  ⟨(2900,2934),[20]⟩,
  ⟨(2911,2945),[21, 51, 124, 190]⟩,
  ⟨(2947,2983),[41, 87, 138, 204]⟩,
  ⟨(2948,2982),[30, 99]⟩,
  ⟨(2959,2993),[2, 27, 38, 68, 71, 84, 113, 119, 150, 161, 168, 192]⟩,
  ⟨(2960,2992),[48, 59, 63, 70, 79, 92]⟩,
  ⟨(2966,3002),[115]⟩,
  ⟨(2978,3012),[112, 122, 129, 133, 142, 163, 172, 175, 178, 180, 196]⟩,
  ⟨(3201,3240),[88, 101, 151, 154]⟩,
  ⟨(3213,3250),[18, 24, 28, 91, 117, 127, 131, 157]⟩,
  ⟨(3214,3249),[49, 104]⟩,
  ⟨(3220,3259),[130]⟩,
  ⟨(3232,3269),[134]⟩,
  ⟨(3249,3288),[42, 108, 147, 189]⟩,
  ⟨(3250,3287),[4, 78]⟩,
  ⟨(3261,3298),[9, 57, 120, 173]⟩,
  ⟨(3268,3307),[143, 188]⟩,
  ⟨(3280,3317),[152, 155, 158, 166, 176, 186, 193, 195]⟩,
  ⟨(3503,3545),[6, 45, 54, 128, 197, 200]⟩,
  ⟨(3515,3555),[10, 62, 74, 98, 105, 132, 145, 153, 174, 177]⟩,
  ⟨(3516,3554),[73]⟩,
  ⟨(3551,3593),[93, 160]⟩,
  ⟨(3552,3592),[34, 40, 52, 86, 103, 106]⟩,
  ⟨(3563,3603),[58, 164]⟩,
  ⟨(3582,3622),[146, 206]⟩,
  ⟨(3806,3849),[47, 100]⟩,
  ⟨(3817,3860),[39, 50, 75, 81, 165, 179, 201, 205]⟩,
  ⟨(3853,3898),[32, 53, 67, 181, 187, 191]⟩,
  ⟨(3865,3908),[65, 171]⟩,
  ⟨(3872,3917),[139, 149, 198, 202]⟩,
  ⟨(3884,3927),[169, 183]⟩,
  ⟨(4107,4155),[102, 141]⟩,
  ⟨(4119,4165),[77, 182]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x777ffffffbff6feffffffffffffffbfeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4126,4174),[156, 199]⟩,
  ⟨(4138,4184),[159, 203]⟩,
  ⟨(4155,4203),[80, 90, 148, 170]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1893
