module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2888
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 339), (300, 298), (300, 298), (329, 339), (192, 191), (192, 190), (192, 190), (288, 277), (288, 277), (318, 319), (318, 319), (318, 319), (318, 319), (300, 298), (300, 298), (287, 289), (287, 289), (287, 289), (287, 289), (287, 289), (287, 289)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1200),[143]⟩,
  ⟨(1258,1274),[57, 100]⟩,
  ⟨(1421,1437),[18, 40]⟩,
  ⟨(1497,1505),[6, 13, 44, 50]⟩,
  ⟨(1722,1734),[56]⟩,
  ⟨(1770,1786),[19, 31]⟩,
  ⟨(1846,1854),[8]⟩,
  ⟨(1903,1906),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1903,1907),[0, 7, 144, 150]⟩,
  ⟨(2192,2193),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2192,2194),[5, 43, 149, 176]⟩,
  ⟨(2348,2360),[27, 39]⟩,
  ⟨(2420,2432),[48]⟩,
  ⟨(2499,2506),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2565,2581),[58, 64, 101, 107]⟩,
  ⟨(2697,2709),[25, 34]⟩,
  ⟨(2746,2770),[17, 33, 158, 169]⟩,
  ⟨(2767,2770),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2768,2770),[14, 51, 155, 181]⟩,
  ⟨(2788,2793),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2829,2830),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2852,2870),[63, 90, 106, 133]⟩,
  ⟨(3035,3057),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3054,3059),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3055,3059),[49, 55, 180, 185]⟩,
  ⟨(3116,3119),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3366,3367),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3424,3428),[72, 83, 115, 126]⟩,
  ⟨(3426,3429),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3426,3448),[69, 95, 112, 138]⟩,
  ⟨(3654,3655),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3713,3715),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3713,3737),[94, 99, 137, 142]⟩,
  ⟨(3715,3716),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2888
