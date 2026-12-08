module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2828
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(330, 326), (281, 277), (330, 326), (330, 326), (199, 199), (195, 195), (195, 195), (289, 290), (289, 290), (337, 338), (337, 338), (289, 290), (289, 290), (281, 277), (330, 326), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318), (317, 318)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1206,1222),[100, 143]⟩,
  ⟨(1304,1320),[57]⟩,
  ⟨(1529,1534),[6, 18, 40, 50]⟩,
  ⟨(1625,1630),[13, 44]⟩,
  ⟨(1790,1796),[19]⟩,
  ⟨(1886,1892),[8, 31]⟩,
  ⟨(1902,1908),[56]⟩,
  ⟨(1939,1944),[0, 7, 144, 150]⟩,
  ⟨(1943,1948),[1, 29, 102, 123]⟩,
  ⟨(1944,1949),[3, 15, 61, 70]⟩,
  ⟨(2257,2261),[5, 43, 149, 176]⟩,
  ⟨(2261,2265),[11, 16, 110, 114]⟩,
  ⟨(2262,2266),[2, 36, 60, 85]⟩,
  ⟨(2424,2432),[39]⟩,
  ⟨(2498,2511),[104, 113, 147, 156]⟩,
  ⟨(2520,2528),[27, 48]⟩,
  ⟨(2591,2604),[58, 64, 101, 107]⟩,
  ⟨(2595,2608),[59, 80, 145, 166]⟩,
  ⟨(2781,2790),[25, 34]⟩,
  ⟨(2816,2828),[103, 128, 146, 171]⟩,
  ⟨(2837,2839),[17, 33, 158, 169]⟩,
  ⟨(2841,2843),[4, 23, 105, 119]⟩,
  ⟨(2893,2895),[14, 51, 155, 181]⟩,
  ⟨(2897,2899),[41, 46, 131, 135]⟩,
  ⟨(2898,2900),[22, 53, 75, 97]⟩,
  ⟨(2909,2921),[63, 90, 106, 133]⟩,
  ⟨(2913,2925),[67, 71, 153, 157]⟩,
  ⟨(2938,2940),[9, 30, 65, 81]⟩,
  ⟨(3155,3156),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3159,3160),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3211,3212),[49, 55, 180, 185]⟩,
  ⟨(3215,3216),[28, 54, 122, 141]⟩,
  ⟨(3216,3217),[42, 52, 89, 96]⟩,
  ⟨(3256,3257),[12, 24, 35, 45, 68, 77, 84, 91]⟩,
  ⟨(3452,3462),[118, 140, 161, 183]⟩,
  ⟨(3489,3499),[72, 83, 115, 126]⟩,
  ⟨(3492,3502),[108, 124, 151, 167]⟩,
  ⟨(3493,3503),[62, 76, 148, 162]⟩,
  ⟨(3545,3555),[69, 95, 112, 138]⟩,
  ⟨(3549,3559),[88, 92, 174, 178]⟩,
  ⟨(3770,3779),[132, 139, 175, 182]⟩,
  ⟨(3807,3816),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3810,3819),[111, 120, 127, 134, 154, 163, 170, 177]⟩,
  ⟨(3811,3820),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3863,3872),[94, 99, 137, 142]⟩,
  ⟨(3867,3876),[79, 98, 165, 184]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 186 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 186 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2828
