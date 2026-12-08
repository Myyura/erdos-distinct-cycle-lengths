module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2189
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (305, 306), (305, 306), (305, 306), (181, 180), (181, 180), (230, 230), (318, 318), (318, 318), (318, 318), (318, 318), (272, 272), (272, 272), (305, 306), (305, 306), (308, 309), (308, 309), (308, 309), (308, 309), (308, 309), (308, 309)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1220,1224),[57, 100, 143]⟩,
  ⟨(1468,1471),[6, 50]⟩,
  ⟨(1560,1563),[13, 18, 40, 44]⟩,
  ⟨(1796,1798),[8, 19]⟩,
  ⟨(1848,1854),[56]⟩,
  ⟨(1888,1890),[31]⟩,
  ⟨(1916,1917),[1, 29, 102, 123]⟩,
  ⟨(1919,1921),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(2224,2226),[11, 16, 110, 114]⟩,
  ⟨(2227,2230),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2412,2416),[39, 48]⟩,
  ⟨(2504,2508),[27]⟩,
  ⟨(2526,2529),[59, 80, 145, 166]⟩,
  ⟨(2529,2533),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2740,2743),[25, 34]⟩,
  ⟨(2768,2770),[4, 23, 105, 119]⟩,
  ⟨(2834,2838),[67, 71, 153, 157]⟩,
  ⟨(2837,2842),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2840,2844),[41, 46, 131, 135]⟩,
  ⟨(2843,2848),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2863,2866),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(3076,3079),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3148,3153),[28, 54, 122, 141]⟩,
  ⟨(3151,3157),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3171,3175),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3378,3382),[62, 76, 148, 162]⟩,
  ⟨(3450,3456),[88, 92, 174, 178]⟩,
  ⟨(3453,3460),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3473,3478),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3686,3691),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3758,3765),[79, 98, 165, 184]⟩,
  ⟨(3761,3769),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3781,3787),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2189
