module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2340
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 302), (276, 278), (295, 297), (300, 302), (300, 302), (300, 302), (300, 302), (300, 302), (276, 278), (267, 269), (295, 297), (295, 297), (300, 302), (300, 302), (300, 302), (295, 297), (276, 278), (295, 297), (309, 311), (309, 311), (276, 278)]
def word : Nat → Nat := fun i => (masks1_59[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1447,1457),[88, 109]⟩,
  ⟨(1452,1462),[14]⟩,
  ⟨(1490,1500),[29, 83]⟩,
  ⟨(1495,1505),[116]⟩,
  ⟨(1508,1518),[121]⟩,
  ⟨(1742,1754),[7, 15, 38]⟩,
  ⟨(1747,1759),[4, 161]⟩,
  ⟨(1752,1764),[16]⟩,
  ⟨(1765,1777),[21]⟩,
  ⟨(1790,1802),[55]⟩,
  ⟨(1813,1825),[5]⟩,
  ⟨(2037,2051),[130]⟩,
  ⟨(2042,2056),[0, 9, 22, 56, 70, 77, 97, 140]⟩,
  ⟨(2047,2061),[3]⟩,
  ⟨(2052,2066),[1]⟩,
  ⟨(2065,2079),[69]⟩,
  ⟨(2337,2353),[33, 110, 192]⟩,
  ⟨(2342,2358),[31, 43, 49, 84, 95, 113]⟩,
  ⟨(2347,2363),[18, 60, 118, 123, 129, 136, 172]⟩,
  ⟨(2355,2371),[12]⟩,
  ⟨(2589,2607),[124]⟩,
  ⟨(2599,2617),[19]⟩,
  ⟨(2637,2655),[34, 99, 119, 137, 145, 185]⟩,
  ⟨(2642,2660),[36, 44, 63, 64, 86, 96, 133]⟩,
  ⟨(2647,2665),[131, 138, 149, 160]⟩,
  ⟨(2655,2673),[13]⟩,
  ⟨(2660,2678),[114, 135]⟩,
  ⟨(2665,2683),[6, 20, 61, 101]⟩,
  ⟨(2884,2904),[23]⟩,
  ⟨(2889,2909),[47, 52]⟩,
  ⟨(2894,2914),[24]⟩,
  ⟨(2907,2927),[28]⟩,
  ⟨(2932,2952),[30, 91, 102, 203]⟩,
  ⟨(2937,2957),[39, 87, 117, 167, 178, 201, 202]⟩,
  ⟨(2942,2962),[2, 62, 71, 72, 85, 120, 163]⟩,
  ⟨(2947,2967),[111]⟩,
  ⟨(2955,2975),[42, 94]⟩,
  ⟨(2960,2980),[122, 128, 171, 176]⟩,
  ⟨(2965,2985),[76, 89]⟩,
  ⟨(2970,2990),[166]⟩,
  ⟨(3184,3206),[92, 104]⟩,
  ⟨(3189,3211),[26, 152]⟩,
  ⟨(3194,3216),[17, 126, 153]⟩,
  ⟨(3199,3221),[74, 81]⟩,
  ⟨(3204,3226),[164]⟩,
  ⟨(3232,3254),[8, 147, 188]⟩,
  ⟨(3237,3259),[11, 46, 59, 155, 169, 179, 190, 191, 195, 200]⟩,
  ⟨(3242,3264),[57]⟩,
  ⟨(3255,3277),[27, 41, 75, 82]⟩,
  ⟨(3260,3282),[154, 194]⟩,
  ⟨(3484,3508),[10, 45, 198]⟩,
  ⟨(3489,3513),[25, 125, 132, 150, 187, 196]⟩,
  ⟨(3494,3518),[65, 78, 79, 98, 127, 134, 141]⟩,
  ⟨(3499,3523),[67, 151]⟩,
  ⟨(3504,3528),[175]⟩,
  ⟨(3527,3551),[146]⟩,
  ⟨(3532,3556),[37, 90, 158]⟩,
  ⟨(3537,3561),[73, 156, 168]⟩,
  ⟨(3542,3566),[58]⟩,
  ⟨(3547,3571),[162]⟩,
  ⟨(3555,3579),[35, 48, 53, 68, 100]⟩,
  ⟨(3560,3584),[115, 142, 204]⟩,
  ⟨(3779,3805),[106, 157]⟩,
  ⟨(3784,3810),[50, 103, 159]⟩,
  ⟨(3789,3815),[40, 51, 112, 197]⟩,
  ⟨(3794,3820),[80, 174]⟩,
  ⟨(3799,3825),[173]⟩,
  ⟨(3807,3833),[54, 108]⟩,
  ⟨(3822,3848),[177]⟩,
  ⟨(3827,3853),[144]⟩,
  ⟨(3832,3858),[32, 182, 193]⟩,
  ⟨(3837,3863),[66, 180, 186]⟩,
  ⟨(3850,3876),[148, 199]⟩,
  ⟨(3860,3886),[143, 165, 184, 189]⟩,
  ⟨(4084,4112),[105]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffff5ffbfffffff7fffffff7ffdfffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4089,4117),[139, 181]⟩,
  ⟨(4094,4122),[183]⟩,
  ⟨(4127,4155),[93]⟩,
  ⟨(4132,4160),[170]⟩,
  ⟨(4145,4173),[107]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1fffff5ffbfffffff7fffffff7ffdfffffffffffffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2340
