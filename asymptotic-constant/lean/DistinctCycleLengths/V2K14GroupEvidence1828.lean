module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1828
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 314), (313, 314), (313, 314), (313, 314), (220, 215), (207, 208), (188, 191), (293, 297), (293, 297), (294, 297), (294, 297), (294, 297), (294, 297), (313, 314), (313, 314), (293, 289), (293, 289), (293, 289), (293, 289), (293, 289), (293, 289)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1252,1256),[57, 100, 143]⟩,
  ⟨(1461,1465),[18, 40]⟩,
  ⟨(1461,1467),[6, 13, 44, 50]⟩,
  ⟨(1734,1758),[56]⟩,
  ⟨(1760,1766),[19, 31]⟩,
  ⟨(1762,1766),[8]⟩,
  ⟨(1902,1910),[0, 7, 144, 150]⟩,
  ⟨(1914,1917),[3, 15, 61, 70]⟩,
  ⟨(1933,1934),[1, 29, 102, 123]⟩,
  ⟨(2195,2199),[5, 43, 149, 176]⟩,
  ⟨(2206,2207),[2, 36, 60, 85]⟩,
  ⟨(2223,2226),[11, 16, 110, 114]⟩,
  ⟨(2344,2346),[27, 39]⟩,
  ⟨(2344,2348),[48]⟩,
  ⟨(2528,2538),[58, 64, 101, 107]⟩,
  ⟨(2540,2545),[104, 113, 147, 156]⟩,
  ⟨(2559,2562),[59, 80, 145, 166]⟩,
  ⟨(2641,2649),[25, 34]⟩,
  ⟨(2777,2781),[14, 51, 155, 181]⟩,
  ⟨(2781,2793),[17, 33, 158, 169]⟩,
  ⟨(2784,2793),[22, 53, 75, 97]⟩,
  ⟨(2795,2800),[9, 30, 65, 81]⟩,
  ⟨(2801,2812),[41, 46, 131, 135]⟩,
  ⟨(2814,2817),[4, 23, 105, 119]⟩,
  ⟨(2821,2827),[63, 90, 106, 133]⟩,
  ⟨(2833,2834),[103, 128, 146, 171]⟩,
  ⟨(2851,2852),[67, 71, 153, 157]⟩,
  ⟨(3066,3074),[49, 55, 180, 185]⟩,
  ⟨(3073,3086),[42, 52, 89, 96]⟩,
  ⟨(3074,3082),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3088,3089),[12, 24, 35, 45, 68, 77, 84, 91]⟩,
  ⟨(3090,3105),[28, 54, 122, 141]⟩,
  ⟨(3106,3107),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3405,3407),[69, 95, 112, 138]⟩,
  ⟨(3407,3421),[72, 83, 115, 126]⟩,
  ⟨(3412,3419),[118, 140, 161, 183]⟩,
  ⟨(3421,3428),[108, 124, 151, 167]⟩,
  ⟨(3429,3438),[88, 92, 174, 178]⟩,
  ⟨(3440,3445),[62, 76, 148, 162]⟩,
  ⟨(3694,3700),[94, 99, 137, 142]⟩,
  ⟨(3700,3710),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3701,3712),[132, 139, 175, 182]⟩,
  ⟨(3714,3717),[111, 120, 127, 134, 154, 163, 170, 177]⟩,
  ⟨(3718,3731),[79, 98, 165, 184]⟩,
  ⟨(3733,3734),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1828
