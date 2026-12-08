module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1831
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 302), (311, 333), (298, 294), (306, 302), (171, 177), (199, 205), (199, 205), (319, 317), (319, 317), (306, 278), (306, 278), (319, 317), (319, 317), (311, 333), (298, 294), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1208),[57]⟩,
  ⟨(1218,1254),[143]⟩,
  ⟨(1234,1270),[100]⟩,
  ⟨(1459,1512),[13, 44]⟩,
  ⟨(1537,1538),[6, 18, 40, 50]⟩,
  ⟨(1792,1850),[8, 31]⟩,
  ⟨(1800,1806),[56]⟩,
  ⟨(1870,1876),[19]⟩,
  ⟨(1912,1913),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1932,1933),[0, 7, 144, 150]⟩,
  ⟨(2212,2214),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2232,2234),[5, 43, 149, 176]⟩,
  ⟨(2394,2450),[27, 48]⟩,
  ⟨(2472,2476),[39]⟩,
  ⟨(2501,2508),[59, 80, 145, 166]⟩,
  ⟨(2534,2579),[104, 113, 147, 156]⟩,
  ⟨(2537,2544),[58, 64, 101, 107]⟩,
  ⟨(2727,2788),[25, 34]⟩,
  ⟨(2770,2824),[9, 30, 65, 81]⟩,
  ⟨(2802,2808),[67, 71, 153, 157]⟩,
  ⟨(2812,2816),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2832,2836),[14, 51, 155, 181]⟩,
  ⟨(2834,2880),[103, 128, 146, 171]⟩,
  ⟨(2838,2844),[63, 90, 106, 133]⟩,
  ⟨(2848,2850),[4, 23, 105, 119]⟩,
  ⟨(2868,2870),[17, 33, 158, 169]⟩,
  ⟨(3071,3124),[12, 24, 35, 45, 68, 77, 84, 91]⟩,
  ⟨(3112,3117),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3132,3137),[49, 55, 180, 185]⟩,
  ⟨(3149,3150),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3169,3170),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3404,3408),[88, 92, 174, 178]⟩,
  ⟨(3434,3482),[118, 140, 161, 183]⟩,
  ⟨(3436,3446),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3440,3444),[69, 95, 112, 138]⟩,
  ⟨(3472,3482),[72, 83, 115, 126]⟩,
  ⟨(3705,3708),[79, 98, 165, 184]⟩,
  ⟨(3734,3783),[132, 139, 175, 182]⟩,
  ⟨(3737,3746),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3741,3744),[94, 99, 137, 142]⟩,
  ⟨(3773,3782),[73, 78, 82, 87, 116, 121, 125, 130]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1831
