module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2432
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 284), (274, 275), (274, 275), (274, 275), (274, 275), (278, 275), (274, 275), (274, 270), (274, 275), (274, 275), (291, 292), (274, 275), (274, 275), (289, 289), (289, 289), (284, 284), (274, 275), (274, 275), (284, 284), (289, 289), (289, 289)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1118),[51]⟩,
  ⟨(1121,1123),[0, 76, 94]⟩,
  ⟨(1123,1130),[136]⟩,
  ⟨(1126,1128),[2]⟩,
  ⟨(1138,1140),[5]⟩,
  ⟨(1668,1673),[52, 118]⟩,
  ⟨(1669,1673),[1, 75]⟩,
  ⟨(1674,1678),[95]⟩,
  ⟨(1686,1690),[4, 50]⟩,
  ⟨(1918,1920),[14]⟩,
  ⟨(1939,1942),[6]⟩,
  ⟨(2213,2216),[28]⟩,
  ⟨(2218,2221),[117]⟩,
  ⟨(2222,2228),[96]⟩,
  ⟨(2223,2226),[53]⟩,
  ⟨(2229,2235),[3]⟩,
  ⟨(2234,2240),[49]⟩,
  ⟨(2239,2245),[74]⟩,
  ⟨(2486,2488),[36]⟩,
  ⟨(2490,2493),[10, 40]⟩,
  ⟨(2491,2493),[15, 16, 60, 85, 106]⟩,
  ⟨(2495,2498),[11, 12, 41, 42, 64, 102, 127]⟩,
  ⟨(2496,2498),[17, 107, 108]⟩,
  ⟨(2500,2503),[65, 66, 145]⟩,
  ⟨(2503,2505),[18, 32]⟩,
  ⟨(2507,2510),[44]⟩,
  ⟨(2508,2510),[19, 20, 33, 34, 56, 110, 119]⟩,
  ⟨(2512,2515),[7, 8, 68, 77, 98]⟩,
  ⟨(2513,2515),[57, 58, 137]⟩,
  ⟨(2517,2520),[9, 99, 100]⟩,
  ⟨(2763,2764),[25]⟩,
  ⟨(2768,2769),[29]⟩,
  ⟨(2773,2774),[54]⟩,
  ⟨(2777,2785),[48]⟩,
  ⟨(2782,2790),[97]⟩,
  ⟨(2787,2795),[73]⟩,
  ⟨(2790,2791),[116]⟩,
  ⟨(3059,3061),[37, 38, 123]⟩,
  ⟨(3063,3066),[81]⟩,
  ⟨(3064,3066),[39, 61, 62, 86, 87, 124, 125, 141, 162]⟩,
  ⟨(3068,3071),[13, 43, 82, 83, 103, 104, 128, 129, 158]⟩,
  ⟨(3069,3071),[63, 88, 109, 142, 143, 163, 164]⟩,
  ⟨(3073,3076),[67, 105, 130, 146, 147]⟩,
  ⟨(3076,3078),[89]⟩,
  ⟨(3078,3081),[148]⟩,
  ⟨(3080,3083),[45, 46, 131]⟩,
  ⟨(3081,3083),[21, 35, 90, 91, 111, 112, 120, 121, 166]⟩,
  ⟨(3085,3088),[47, 69, 70, 78, 79, 132, 133, 149, 154]⟩,
  ⟨(3086,3088),[59, 113, 122, 138, 139]⟩,
  ⟨(3090,3093),[71, 80, 101, 150, 151, 155, 156]⟩,
  ⟨(3091,3093),[140]⟩,
  ⟨(3317,3318),[26, 30]⟩,
  ⟨(3330,3340),[72, 135]⟩,
  ⟨(3334,3335),[23, 55]⟩,
  ⟨(3339,3340),[115]⟩,
  ⟨(3637,3639),[126]⟩,
  ⟨(3641,3644),[84, 159, 160]⟩,
  ⟨(3642,3644),[144, 165]⟩,
  ⟨(3646,3649),[161]⟩,
  ⟨(3654,3656),[92, 167, 168]⟩,
  ⟨(3658,3661),[134]⟩,
  ⟨(3659,3661),[169]⟩,
  ⟨(3663,3666),[152, 157]⟩,
  ⟨(3865,3868),[27]⟩,
  ⟨(3877,3880),[31]⟩,
  ⟨(3882,3885),[22, 93, 114]⟩,
  ⟨(3883,3895),[153]⟩,
  ⟨(3887,3890),[24]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 170 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 170 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2432
