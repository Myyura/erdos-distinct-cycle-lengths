module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_05

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2427
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 291), (292, 293), (290, 291), (288, 289), (291, 292), (290, 291), (290, 291), (288, 289), (291, 292), (292, 293), (292, 293), (291, 292), (291, 292), (292, 293), (291, 292), (292, 293), (291, 292), (292, 293), (288, 289), (292, 293), (288, 289)]
def word : Nat → Nat := fun i => (masks1_46[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1450,1455),[3, 158]⟩,
  ⟨(1454,1459),[15]⟩,
  ⟨(1455,1460),[29, 120]⟩,
  ⟨(1458,1463),[59]⟩,
  ⟨(1739,1745),[0]⟩,
  ⟨(1742,1748),[7, 21, 44, 85]⟩,
  ⟨(1743,1749),[107]⟩,
  ⟨(1744,1750),[1]⟩,
  ⟨(1745,1751),[43, 51]⟩,
  ⟨(1747,1753),[166]⟩,
  ⟨(2028,2035),[11]⟩,
  ⟨(2031,2038),[12, 157]⟩,
  ⟨(2032,2039),[13, 30]⟩,
  ⟨(2033,2040),[58]⟩,
  ⟨(2034,2041),[5, 17, 22, 48, 57, 133]⟩,
  ⟨(2036,2043),[32]⟩,
  ⟨(2037,2044),[128, 162, 202]⟩,
  ⟨(2321,2329),[8, 70]⟩,
  ⟨(2322,2330),[19]⟩,
  ⟨(2323,2331),[41, 109, 181]⟩,
  ⟨(2324,2332),[62, 71, 100]⟩,
  ⟨(2326,2334),[110]⟩,
  ⟨(2327,2335),[2]⟩,
  ⟨(2329,2337),[114, 116]⟩,
  ⟨(2613,2622),[4, 16, 47, 54, 60, 112, 121, 194]⟩,
  ⟨(2615,2624),[31, 118, 192]⟩,
  ⟨(2616,2625),[74, 95, 96, 149, 163, 193]⟩,
  ⟨(2617,2626),[36, 49]⟩,
  ⟨(2619,2628),[159]⟩,
  ⟨(2902,2912),[26, 27, 35, 52, 69, 108, 167]⟩,
  ⟨(2903,2913),[39, 63, 72, 79]⟩,
  ⟨(2904,2914),[40]⟩,
  ⟨(2905,2915),[20, 34, 84, 126, 131, 160, 170, 204]⟩,
  ⟨(2906,2916),[9, 33, 67, 86, 169, 180]⟩,
  ⟨(2907,2917),[144, 168]⟩,
  ⟨(2908,2918),[61, 145, 146, 174, 197]⟩,
  ⟨(2909,2919),[45, 173, 187]⟩,
  ⟨(2910,2920),[46, 182]⟩,
  ⟨(2912,2922),[151]⟩,
  ⟨(2913,2923),[154, 175]⟩,
  ⟨(3191,3202),[14, 134]⟩,
  ⟨(3192,3203),[113, 122]⟩,
  ⟨(3193,3204),[6, 23]⟩,
  ⟨(3194,3205),[24, 37, 50, 55, 93]⟩,
  ⟨(3195,3206),[65, 66, 77, 190]⟩,
  ⟨(3196,3207),[64, 76, 88, 101]⟩,
  ⟨(3197,3208),[18, 25, 38, 56, 91, 123, 141, 172, 178]⟩,
  ⟨(3198,3209),[119, 135]⟩,
  ⟨(3199,3210),[94, 136]⟩,
  ⟨(3200,3211),[140, 201]⟩,
  ⟨(3201,3212),[129]⟩,
  ⟨(3205,3216),[164]⟩,
  ⟨(3480,3492),[42]⟩,
  ⟨(3481,3493),[28, 68, 124, 198]⟩,
  ⟨(3483,3495),[183]⟩,
  ⟨(3484,3496),[78, 98, 106, 125]⟩,
  ⟨(3485,3497),[161, 200]⟩,
  ⟨(3486,3498),[143]⟩,
  ⟨(3487,3499),[73, 89, 99, 105]⟩,
  ⟨(3488,3500),[115, 138]⟩,
  ⟨(3489,3501),[10, 147, 152, 171, 189, 206]⟩,
  ⟨(3490,3502),[53]⟩,
  ⟨(3491,3503),[97]⟩,
  ⟨(3492,3504),[117, 153]⟩,
  ⟨(3771,3784),[75, 82]⟩,
  ⟨(3773,3786),[150, 186]⟩,
  ⟨(3776,3789),[81, 83, 102, 111, 148, 177, 179, 185]⟩,
  ⟨(3777,3790),[92, 196]⟩,
  ⟨(3778,3791),[191]⟩,
  ⟨(3779,3792),[87]⟩,
  ⟨(3780,3793),[155, 165, 184]⟩,
  ⟨(3781,3794),[156]⟩,
  ⟨(3784,3797),[130, 195]⟩,
  ⟨(3785,3798),[142]⟩,
  ⟨(3788,3801),[203]⟩,
  ⟨(4064,4078),[104, 127]⟩,
  ⟨(4065,4079),[137, 139]⟩,
  ⟨(4067,4081),[80]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x5f7feffeffffffffffefffffff7ffbffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4068,4082),[90, 132, 176, 199]⟩,
  ⟨(4071,4085),[103]⟩,
  ⟨(4072,4086),[205]⟩,
  ⟨(4076,4090),[188]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x5f7feffeffffffffffefffffff7ffbffffffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2427
