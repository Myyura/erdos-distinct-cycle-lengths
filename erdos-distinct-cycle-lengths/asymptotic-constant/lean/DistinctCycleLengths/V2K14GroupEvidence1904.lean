module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1904
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (308, 312), (290, 291), (290, 291), (284, 289), (290, 291), (290, 291), (292, 297), (290, 291), (290, 291), (290, 291), (290, 291), (290, 291), (287, 290), (290, 291)]
def word : Nat → Nat := fun i => (masks1_50[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1444,1453),[43, 64]⟩,
  ⟨(1449,1460),[159]⟩,
  ⟨(1450,1455),[15]⟩,
  ⟨(1465,1475),[5]⟩,
  ⟨(1468,1476),[0]⟩,
  ⟨(1733,1749),[115]⟩,
  ⟨(1734,1744),[29]⟩,
  ⟨(1736,1750),[132]⟩,
  ⟨(1737,1745),[38, 55]⟩,
  ⟨(1740,1746),[20, 56]⟩,
  ⟨(1742,1752),[106, 157]⟩,
  ⟨(1758,1767),[3, 16]⟩,
  ⟨(1760,1773),[160]⟩,
  ⟨(2021,2034),[14]⟩,
  ⟨(2024,2035),[7]⟩,
  ⟨(2027,2036),[1]⟩,
  ⟨(2030,2037),[4, 36]⟩,
  ⟨(2032,2043),[111, 120, 189]⟩,
  ⟨(2048,2058),[49, 57]⟩,
  ⟨(2311,2325),[9]⟩,
  ⟨(2314,2326),[79]⟩,
  ⟨(2316,2332),[149]⟩,
  ⟨(2317,2327),[6, 63]⟩,
  ⟨(2320,2328),[48, 100]⟩,
  ⟨(2329,2346),[13, 67]⟩,
  ⟨(2332,2347),[8, 44, 93]⟩,
  ⟨(2335,2348),[41]⟩,
  ⟨(2340,2355),[110, 172]⟩,
  ⟨(2601,2616),[24, 81, 99]⟩,
  ⟨(2604,2617),[34, 92]⟩,
  ⟨(2606,2623),[113, 144, 164]⟩,
  ⟨(2607,2618),[21, 42, 50, 58]⟩,
  ⟨(2609,2624),[108, 152, 175]⟩,
  ⟨(2610,2619),[69, 86]⟩,
  ⟨(2612,2625),[161, 171, 204]⟩,
  ⟨(2622,2638),[30]⟩,
  ⟨(2624,2644),[116]⟩,
  ⟨(2625,2639),[18, 54, 62]⟩,
  ⟨(2627,2645),[162]⟩,
  ⟨(2628,2640),[19, 39]⟩,
  ⟨(2630,2646),[107, 158]⟩,
  ⟨(2891,2907),[28, 65]⟩,
  ⟨(2893,2913),[131, 166]⟩,
  ⟨(2894,2908),[22, 46]⟩,
  ⟨(2896,2914),[169, 176, 184]⟩,
  ⟨(2897,2909),[17, 71]⟩,
  ⟨(2899,2915),[139, 163, 190]⟩,
  ⟨(2902,2916),[125, 173, 199]⟩,
  ⟨(2911,2934),[118]⟩,
  ⟨(2912,2929),[33, 82]⟩,
  ⟨(2914,2935),[135, 145]⟩,
  ⟨(2915,2930),[2, 51]⟩,
  ⟨(2917,2936),[109, 194, 202]⟩,
  ⟨(2918,2931),[37, 60, 70]⟩,
  ⟨(2920,2937),[121]⟩,
  ⟨(3181,3198),[31, 47, 68]⟩,
  ⟨(3183,3204),[119, 133]⟩,
  ⟨(3186,3205),[136]⟩,
  ⟨(3187,3200),[75]⟩,
  ⟨(3189,3206),[143, 201]⟩,
  ⟨(3190,3201),[53, 61]⟩,
  ⟨(3192,3207),[137]⟩,
  ⟨(3199,3219),[10, 27, 84]⟩,
  ⟨(3201,3225),[147, 167]⟩,
  ⟨(3202,3220),[11, 23, 80]⟩,
  ⟨(3204,3226),[128, 148, 168, 185]⟩,
  ⟨(3205,3221),[105]⟩,
  ⟨(3208,3222),[73, 101]⟩,
  ⟨(3210,3228),[124, 192, 200]⟩,
  ⟨(3471,3489),[35, 78, 85, 94]⟩,
  ⟨(3473,3495),[146, 188]⟩,
  ⟨(3474,3490),[12, 97]⟩,
  ⟨(3476,3496),[117, 127, 197]⟩,
  ⟨(3479,3497),[112, 122]⟩,
  ⟨(3480,3492),[40, 89]⟩,
  ⟨(3482,3498),[151, 193]⟩,
  ⟨(3489,3510),[25, 32, 77, 98]⟩,
  ⟨(3491,3516),[170]⟩,
  ⟨(3492,3511),[26]⟩,
  ⟨(3494,3517),[114, 165, 196]⟩,
  ⟨(3495,3512),[59, 74, 90]⟩,
  ⟨(3497,3518),[142, 153, 174]⟩,
  ⟨(3498,3513),[52, 87]⟩,
  ⟨(3500,3519),[138, 154, 203]⟩,
  ⟨(3761,3780),[76]⟩,
  ⟨(3763,3786),[150, 178, 198]⟩,
  ⟨(3764,3781),[83]⟩,
  ⟨(3766,3787),[129, 181, 186]⟩,
  ⟨(3767,3782),[91, 102]⟩,
  ⟨(3769,3788),[126, 195]⟩,
  ⟨(3770,3783),[104]⟩,
  ⟨(3772,3789),[155]⟩,
  ⟨(3779,3801),[45, 66, 95]⟩,
  ⟨(3781,3807),[130, 182, 187]⟩,
  ⟨(3782,3802),[96]⟩,
  ⟨(3784,3808),[177]⟩,
  ⟨(3785,3803),[72]⟩,
  ⟨(3787,3809),[123, 140, 156, 191, 205]⟩,
  ⟨(3788,3804),[88]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffff67ffffffffdfbfffffff7fffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 206 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3790,3810),[141]⟩,
  ⟨(4053,4077),[183]⟩,
  ⟨(4071,4098),[134, 179]⟩,
  ⟨(4074,4099),[180]⟩,
  ⟨(4075,4094),[103]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x3fffff67ffffffffdfbfffffff7fffffffffffffffffffffffff = some 0x3fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 206 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 206 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1904
