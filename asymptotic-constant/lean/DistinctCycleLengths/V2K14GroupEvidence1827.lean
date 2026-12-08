module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1827
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 315), (313, 315), (313, 315), (313, 315), (222, 212), (155, 156), (187, 192), (291, 299), (291, 299), (344, 351), (344, 351), (293, 299), (293, 299), (313, 315), (313, 315), (295, 287), (295, 287), (295, 287), (295, 287), (295, 287), (295, 287)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1252,1260),[57, 100, 143]⟩,
  ⟨(1459,1467),[18, 40]⟩,
  ⟨(1459,1471),[6, 50]⟩,
  ⟨(1563,1573),[13, 44]⟩,
  ⟨(1722,1770),[56]⟩,
  ⟨(1758,1770),[19]⟩,
  ⟨(1860,1874),[31]⟩,
  ⟨(1864,1874),[8]⟩,
  ⟨(1900,1915),[0, 7, 144, 150]⟩,
  ⟨(1914,1919),[3, 15, 61, 70]⟩,
  ⟨(1933,1935),[1, 29, 102, 123]⟩,
  ⟨(2195,2202),[5, 43, 149, 176]⟩,
  ⟨(2206,2209),[2, 36, 60, 85]⟩,
  ⟨(2222,2228),[11, 16, 110, 114]⟩,
  ⟨(2344,2348),[39]⟩,
  ⟨(2448,2450),[27]⟩,
  ⟨(2448,2454),[48]⟩,
  ⟨(2526,2545),[58, 64, 101, 107]⟩,
  ⟨(2540,2549),[104, 113, 147, 156]⟩,
  ⟨(2559,2565),[59, 80, 145, 166]⟩,
  ⟨(2741,2759),[25, 34]⟩,
  ⟨(2776,2785),[14, 51, 155, 181]⟩,
  ⟨(2777,2800),[17, 33, 158, 169]⟩,
  ⟨(2780,2799),[22, 53, 75, 97]⟩,
  ⟨(2796,2818),[41, 46, 131, 135]⟩,
  ⟨(2814,2820),[4, 23, 105, 119]⟩,
  ⟨(2821,2832),[63, 90, 106, 133]⟩,
  ⟨(2835,2836),[103, 128, 146, 171]⟩,
  ⟨(2852,2854),[67, 71, 153, 157]⟩,
  ⟨(2897,2908),[9, 30, 65, 81]⟩,
  ⟨(3063,3080),[49, 55, 180, 185]⟩,
  ⟨(3067,3094),[42, 52, 89, 96]⟩,
  ⟨(3072,3087),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3083,3113),[28, 54, 122, 141]⟩,
  ⟨(3107,3109),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3192,3195),[12, 24, 35, 45, 68, 77, 84, 91]⟩,
  ⟨(3403,3430),[72, 83, 115, 126]⟩,
  ⟨(3406,3411),[69, 95, 112, 138]⟩,
  ⟨(3410,3425),[118, 140, 161, 183]⟩,
  ⟨(3426,3444),[88, 92, 174, 178]⟩,
  ⟨(3440,3450),[62, 76, 148, 162]⟩,
  ⟨(3523,3538),[108, 124, 151, 167]⟩,
  ⟨(3693,3706),[94, 99, 137, 142]⟩,
  ⟨(3697,3720),[132, 139, 175, 182]⟩,
  ⟨(3698,3717),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3713,3739),[79, 98, 165, 184]⟩,
  ⟨(3735,3737),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3818,3825),[111, 120, 127, 134, 154, 163, 170, 177]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1827
