module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2932
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 300), (275, 275), (293, 294), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (275, 275), (275, 275), (293, 294), (293, 294), (308, 309), (308, 309), (299, 300), (293, 294), (299, 300), (299, 300), (293, 294), (266, 266), (275, 275)]
def word : Nat → Nat := fun i => (masks1_84[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1438,1441),[1]⟩,
  ⟨(1444,1447),[110]⟩,
  ⟨(1447,1450),[65]⟩,
  ⟨(1483,1488),[29, 82]⟩,
  ⟨(1492,1497),[133]⟩,
  ⟨(1513,1518),[122]⟩,
  ⟨(1725,1729),[31]⟩,
  ⟨(1734,1738),[7, 27, 35]⟩,
  ⟨(1743,1747),[3]⟩,
  ⟨(1746,1750),[17]⟩,
  ⟨(1755,1759),[109]⟩,
  ⟨(1782,1788),[56]⟩,
  ⟨(1791,1797),[11]⟩,
  ⟨(2024,2029),[85]⟩,
  ⟨(2033,2038),[0, 5, 8, 19, 57, 73, 94, 97]⟩,
  ⟨(2042,2047),[126]⟩,
  ⟨(2045,2050),[111]⟩,
  ⟨(2054,2059),[15]⟩,
  ⟨(2323,2329),[2, 38, 84]⟩,
  ⟨(2332,2338),[14, 37, 46, 83, 89, 183]⟩,
  ⟨(2341,2347),[16, 114, 158, 166, 175, 182, 197]⟩,
  ⟨(2353,2359),[124]⟩,
  ⟨(2574,2579),[91]⟩,
  ⟨(2592,2597),[115]⟩,
  ⟨(2622,2629),[9, 58]⟩,
  ⟨(2631,2638),[13, 26, 36, 44, 62, 106, 151]⟩,
  ⟨(2640,2647),[12, 33, 61, 67, 70, 120, 125, 136, 139, 147, 154, 159, 181]⟩,
  ⟨(2649,2656),[119, 130]⟩,
  ⟨(2870,2876),[20]⟩,
  ⟨(2873,2879),[10, 21]⟩,
  ⟨(2882,2888),[53]⟩,
  ⟨(2891,2897),[24]⟩,
  ⟨(2918,2926),[30, 41, 87, 99]⟩,
  ⟨(2921,2929),[28, 59]⟩,
  ⟨(2927,2935),[127, 194]⟩,
  ⟨(2930,2938),[64, 69, 72, 79, 128, 137, 204]⟩,
  ⟨(2939,2947),[43, 60, 92, 95, 131, 134, 149, 179]⟩,
  ⟨(2948,2956),[112, 118, 123, 162, 171]⟩,
  ⟨(3160,3167),[101]⟩,
  ⟨(3169,3176),[88]⟩,
  ⟨(3172,3179),[39, 48]⟩,
  ⟨(3181,3188),[18, 25, 116, 142, 184]⟩,
  ⟨(3190,3197),[113]⟩,
  ⟨(3208,3217),[32, 107]⟩,
  ⟨(3217,3226),[42, 78]⟩,
  ⟨(3220,3229),[66]⟩,
  ⟨(3226,3235),[4, 150, 188, 198]⟩,
  ⟨(3229,3238),[135, 160]⟩,
  ⟨(3238,3247),[23, 76, 96, 173, 174, 196, 203]⟩,
  ⟨(3247,3256),[138, 195]⟩,
  ⟨(3459,3467),[49]⟩,
  ⟨(3468,3476),[6, 45, 190, 200]⟩,
  ⟨(3471,3479),[108]⟩,
  ⟨(3477,3485),[186]⟩,
  ⟨(3480,3488),[63, 74, 98, 104, 117, 141, 161]⟩,
  ⟨(3489,3497),[121, 140, 165, 189, 202]⟩,
  ⟨(3507,3517),[90]⟩,
  ⟨(3516,3526),[54, 93, 105]⟩,
  ⟨(3525,3535),[34, 40, 86, 144, 148]⟩,
  ⟨(3528,3538),[176]⟩,
  ⟨(3534,3544),[167]⟩,
  ⟨(3537,3547),[50, 71, 172, 178]⟩,
  ⟨(3546,3556),[153, 193]⟩,
  ⟨(3758,3767),[22]⟩,
  ⟨(3767,3776),[47, 100, 129]⟩,
  ⟨(3770,3779),[75, 81]⟩,
  ⟨(3776,3785),[145, 187]⟩,
  ⟨(3779,3788),[52, 191]⟩,
  ⟨(3788,3797),[51, 103, 132, 164]⟩,
  ⟨(3797,3806),[163]⟩,
  ⟨(3806,3817),[55]⟩,
  ⟨(3815,3826),[68, 199]⟩,
  ⟨(3824,3835),[156, 169, 201]⟩,
  ⟨(3827,3838),[180]⟩,
  ⟨(3833,3844),[143, 146, 185, 192]⟩,
  ⟨(3845,3856),[168, 177]⟩,
  ⟨(4066,4076),[152]⟩,
  ⟨(4078,4088),[77]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffbffd7ffffffffffffbffffeffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4087,4097),[155, 170]⟩,
  ⟨(4105,4117),[80]⟩,
  ⟨(4114,4126),[157]⟩,
  ⟨(4123,4135),[102]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffffffffbffd7ffffffffffffbffffeffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2932
