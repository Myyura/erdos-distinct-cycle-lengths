module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2842
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(310, 312), (310, 312), (276, 274), (310, 312), (183, 179), (183, 179), (280, 280), (276, 274), (323, 321), (323, 321), (323, 321), (323, 321), (263, 265), (310, 312), (263, 265), (313, 316), (313, 316), (313, 316), (313, 316), (313, 316), (313, 316)]
def word : Nat → Nat := fun i => (masks1_124[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1240,1248),[107]⟩,
  ⟨(1439,1443),[57, 150]⟩,
  ⟨(1585,1590),[13, 18, 40, 44]⟩,
  ⟨(1655,1658),[71, 151]⟩,
  ⟨(1676,1681),[3, 7]⟩,
  ⟨(1758,1767),[6, 50]⟩,
  ⟨(1878,1896),[56]⟩,
  ⟨(1916,1918),[31]⟩,
  ⟨(1940,1945),[1, 29, 109, 130]⟩,
  ⟨(1947,1948),[0, 15, 61, 157]⟩,
  ⟨(1968,1974),[60, 188]⟩,
  ⟨(1992,1994),[5, 36]⟩,
  ⟨(2091,2093),[8, 19]⟩,
  ⟨(2256,2258),[11, 16, 117, 121]⟩,
  ⟨(2261,2263),[2, 43, 88, 155]⟩,
  ⟨(2275,2282),[58, 164]⟩,
  ⟨(2300,2301),[111, 114]⟩,
  ⟨(2544,2548),[27]⟩,
  ⟨(2568,2571),[65, 108, 120, 154]⟩,
  ⟨(2588,2598),[94, 153]⟩,
  ⟨(2594,2606),[104, 163]⟩,
  ⟨(2614,2616),[82, 113, 135, 166]⟩,
  ⟨(2620,2624),[22, 51]⟩,
  ⟨(2634,2640),[9, 33]⟩,
  ⟨(2637,2650),[64, 100, 156, 193]⟩,
  ⟨(2717,2725),[39, 48]⟩,
  ⟨(2759,2764),[59, 81, 152, 176]⟩,
  ⟨(2881,2887),[63, 110, 140, 183]⟩,
  ⟨(2884,2888),[41, 46, 138, 142]⟩,
  ⟨(2887,2895),[14, 53, 76, 194]⟩,
  ⟨(2905,2907),[17, 30, 67, 179]⟩,
  ⟨(2907,2922),[93, 199]⟩,
  ⟨(2927,2932),[69, 95, 174, 178]⟩,
  ⟨(2933,2940),[49, 52]⟩,
  ⟨(2950,2953),[20, 24, 35, 38]⟩,
  ⟨(2970,2976),[66, 74, 158, 167]⟩,
  ⟨(3050,3051),[25, 34]⟩,
  ⟨(3075,3077),[4, 23, 68, 72, 112, 126, 161, 165]⟩,
  ⟨(3197,3204),[28, 54, 129, 148]⟩,
  ⟨(3200,3211),[42, 55, 103, 192]⟩,
  ⟨(3214,3230),[70, 197]⟩,
  ⟨(3220,3221),[12, 26, 32, 45, 77, 86, 168, 184]⟩,
  ⟨(3234,3240),[73, 177]⟩,
  ⟨(3240,3248),[125, 145]⟩,
  ⟨(3258,3260),[115, 133]⟩,
  ⟨(3334,3336),[62, 171]⟩,
  ⟨(3390,3391),[10, 21, 37, 47, 116, 124, 136, 143]⟩,
  ⟨(3507,3519),[101, 119, 147, 170]⟩,
  ⟨(3527,3529),[84, 122, 131, 159]⟩,
  ⟨(3527,3546),[106, 187]⟩,
  ⟨(3547,3556),[79, 83, 162, 189]⟩,
  ⟨(3553,3564),[144, 146]⟩,
  ⟨(3573,3574),[123, 127, 134, 137]⟩,
  ⟨(3596,3608),[91, 98, 185, 191]⟩,
  ⟨(3649,3650),[89, 97, 160, 169]⟩,
  ⟨(3703,3707),[92, 96, 186, 190]⟩,
  ⟨(3820,3835),[99, 139, 149, 196]⟩,
  ⟨(3840,3845),[75, 90, 118, 128, 132, 141, 172, 181]⟩,
  ⟨(3929,3934),[78, 85, 173, 180]⟩,
  ⟨(3962,3966),[87, 102, 182, 195]⟩,
  ⟨(4016,4023),[80, 105, 175, 198]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 200 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 200 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2842
