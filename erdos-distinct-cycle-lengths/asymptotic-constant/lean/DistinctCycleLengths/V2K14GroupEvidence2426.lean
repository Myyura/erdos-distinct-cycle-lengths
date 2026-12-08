module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2426
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 291), (292, 293), (290, 291), (288, 289), (291, 292), (290, 291), (290, 291), (288, 289), (288, 289), (292, 293), (291, 292), (292, 293), (291, 292), (291, 292), (291, 292), (291, 292), (292, 293), (292, 293), (288, 289), (292, 293), (292, 293)]
def word : Nat → Nat := fun i => (masks1_68[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1448,1453),[0]⟩,
  ⟨(1450,1455),[3, 161]⟩,
  ⟨(1454,1459),[29, 56]⟩,
  ⟨(1458,1463),[51, 108]⟩,
  ⟨(1740,1746),[19]⟩,
  ⟨(1742,1748),[14, 35, 105]⟩,
  ⟨(1744,1750),[1, 7]⟩,
  ⟨(1746,1752),[78]⟩,
  ⟨(2028,2035),[18]⟩,
  ⟨(2030,2037),[15, 122]⟩,
  ⟨(2032,2039),[20]⟩,
  ⟨(2034,2041),[5, 31, 36, 44, 61, 106, 154]⟩,
  ⟨(2036,2043),[2, 28, 85, 182]⟩,
  ⟨(2038,2045),[178]⟩,
  ⟨(2322,2330),[4, 30, 33, 37, 107, 112, 162]⟩,
  ⟨(2324,2332),[111, 132, 181, 192]⟩,
  ⟨(2326,2334),[52, 64, 155]⟩,
  ⟨(2328,2336),[79, 81, 100, 174, 186]⟩,
  ⟨(2330,2338),[22, 157]⟩,
  ⟨(2612,2621),[8, 110, 131, 145]⟩,
  ⟨(2614,2623),[34, 41, 63]⟩,
  ⟨(2616,2625),[10, 26, 135, 173]⟩,
  ⟨(2618,2627),[57]⟩,
  ⟨(2620,2629),[72, 74]⟩,
  ⟨(2900,2910),[21]⟩,
  ⟨(2902,2912),[6, 40, 45, 48, 49, 62, 123, 171, 177]⟩,
  ⟨(2904,2914),[9, 66, 86, 117, 119, 136, 143]⟩,
  ⟨(2906,2916),[16, 32, 42, 47, 70, 76, 121, 179]⟩,
  ⟨(2908,2918),[27, 59, 93, 109, 198]⟩,
  ⟨(2910,2920),[24, 54, 58, 128, 163]⟩,
  ⟨(3190,3201),[50, 120]⟩,
  ⟨(3192,3203),[67, 87, 185, 195]⟩,
  ⟨(3194,3205),[12, 46, 113, 156]⟩,
  ⟨(3196,3207),[80, 83, 91, 98, 103, 118, 133, 137, 138, 140, 160, 164, 166, 187, 189, 193]⟩,
  ⟨(3198,3209),[17, 23, 38, 53, 77, 129, 170, 180]⟩,
  ⟨(3200,3211),[82, 96, 125, 153, 158, 199]⟩,
  ⟨(3204,3215),[184, 201]⟩,
  ⟨(3480,3492),[134, 148]⟩,
  ⟨(3482,3494),[13, 169]⟩,
  ⟨(3484,3496),[90, 99, 146, 159]⟩,
  ⟨(3486,3498),[11, 114]⟩,
  ⟨(3488,3500),[73, 84, 88, 95, 124, 139, 152, 167, 183, 188, 191, 196, 204]⟩,
  ⟨(3490,3502),[39, 130]⟩,
  ⟨(3492,3504),[75, 101]⟩,
  ⟨(3496,3508),[176]⟩,
  ⟨(3772,3785),[89]⟩,
  ⟨(3774,3787),[43, 71, 127, 172]⟩,
  ⟨(3776,3789),[60, 65, 94, 97, 116, 144, 147, 149, 150, 165, 168, 197, 202, 203]⟩,
  ⟨(3778,3791),[55]⟩,
  ⟨(3780,3793),[68, 142, 175, 190]⟩,
  ⟨(3782,3795),[25]⟩,
  ⟨(3784,3797),[102, 151, 194]⟩,
  ⟨(4064,4078),[92, 141]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1effffffffffffffffffbff7feffffffffdfffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4068,4082),[104, 115, 200]⟩,
  ⟨(4072,4086),[69, 126]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1effffffffffffffffffbff7feffffffffdfffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 205 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2426
