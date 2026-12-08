module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1766
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 319), (294, 295), (313, 295), (294, 295), (294, 295), (294, 295), (294, 295), (313, 295), (295, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (294, 295), (276, 295), (276, 295), (294, 295), (294, 295)]
def word : Nat → Nat := fun i => (masks1_51[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1470,1475),[1, 17, 43]⟩,
  ⟨(1472,1475),[3, 90]⟩,
  ⟨(1499,1532),[105]⟩,
  ⟨(1728,1770),[13, 40]⟩,
  ⟨(1764,1770),[171, 181]⟩,
  ⟨(1766,1770),[110]⟩,
  ⟨(1770,1802),[55]⟩,
  ⟨(1788,1794),[0, 14]⟩,
  ⟨(1790,1794),[6]⟩,
  ⟨(2022,2065),[11, 25, 54, 192]⟩,
  ⟨(2046,2089),[10]⟩,
  ⟨(2058,2065),[156, 169, 183]⟩,
  ⟨(2060,2065),[37, 58, 113]⟩,
  ⟨(2065,2096),[106]⟩,
  ⟨(2082,2089),[2, 16, 29, 155]⟩,
  ⟨(2084,2089),[4]⟩,
  ⟨(2089,2120),[82]⟩,
  ⟨(2352,2360),[15, 32, 44]⟩,
  ⟨(2354,2360),[21, 22, 74, 75, 91, 115]⟩,
  ⟨(2360,2390),[122]⟩,
  ⟨(2378,2384),[5, 109, 187]⟩,
  ⟨(2384,2414),[67, 107]⟩,
  ⟨(2634,2679),[191]⟩,
  ⟨(2646,2655),[30]⟩,
  ⟨(2648,2655),[9, 89, 112, 124, 150]⟩,
  ⟨(2655,2684),[70, 94, 120]⟩,
  ⟨(2672,2679),[8, 18, 47]⟩,
  ⟨(2679,2708),[69]⟩,
  ⟨(2904,2950),[27, 52, 166, 179, 194, 205]⟩,
  ⟨(2928,2974),[12, 28, 41, 51]⟩,
  ⟨(2940,2950),[158, 196]⟩,
  ⟨(2942,2950),[7, 50, 87, 97, 117, 123, 139, 148, 160, 188]⟩,
  ⟨(2950,2978),[85, 108, 132]⟩,
  ⟨(2964,2974),[31, 45, 157, 172, 182, 195]⟩,
  ⟨(2966,2974),[20, 33, 49, 61, 86, 92, 118, 138, 159]⟩,
  ⟨(2974,3002),[56, 84]⟩,
  ⟨(3198,3245),[168, 180, 204]⟩,
  ⟨(3222,3269),[26, 42, 53]⟩,
  ⟨(3236,3245),[19, 24, 36, 64, 72, 76, 78, 104, 119, 127, 135, 142, 163, 203]⟩,
  ⟨(3245,3272),[83, 134]⟩,
  ⟨(3258,3269),[170, 184, 197]⟩,
  ⟨(3260,3269),[38, 46, 59, 65, 71, 93, 111, 114, 125, 126, 174, 175, 185, 189]⟩,
  ⟨(3269,3296),[57, 121, 144]⟩,
  ⟨(3516,3564),[167, 178, 193, 206]⟩,
  ⟨(3530,3540),[34, 62, 129, 136, 147, 154, 164, 201]⟩,
  ⟨(3540,3566),[68, 96]⟩,
  ⟨(3554,3564),[23, 39, 60, 73, 81, 101, 116, 128, 173, 186]⟩,
  ⟨(3564,3590),[133]⟩,
  ⟨(3824,3835),[48, 99, 131, 141, 152, 162, 176, 190, 199]⟩,
  ⟨(3835,3860),[145]⟩,
  ⟨(3848,3859),[35, 63, 77, 79, 88, 100, 103, 130, 140, 151, 153, 161, 198]⟩,
  ⟨(3859,3884),[95]⟩,
  ⟨(4118,4130),[80, 102, 143, 177]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7affffffffdfffdbfdfffffffffbfffffffbffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4142,4154),[66, 98, 137, 146, 149, 165, 200, 202]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7affffffffdfffdbfdfffffffffbfffffffbffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1766
