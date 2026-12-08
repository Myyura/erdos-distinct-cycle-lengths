module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2239
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(317, 318), (317, 318), (317, 318), (317, 318), (201, 200), (201, 200), (181, 180), (310, 310), (310, 310), (310, 310), (310, 310), (310, 310), (310, 310), (317, 318), (317, 318), (283, 285), (283, 285), (283, 285), (283, 285), (283, 285), (283, 285)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1268,1272),[57, 100, 143]⟩,
  ⟨(1469,1475),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1698,1710),[56]⟩,
  ⟨(1806,1810),[8, 19, 31]⟩,
  ⟨(1919,1921),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1939,1941),[1, 29, 102, 123]⟩,
  ⟨(2202,2206),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2222,2226),[11, 16, 110, 114]⟩,
  ⟨(2372,2380),[27, 39, 48]⟩,
  ⟨(2553,2557),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2573,2577),[59, 80, 145, 166]⟩,
  ⟨(2709,2715),[25, 34]⟩,
  ⟨(2768,2776),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2788,2796),[41, 46, 131, 135]⟩,
  ⟨(2822,2826),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2836,2842),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2842,2846),[4, 23, 105, 119]⟩,
  ⟨(2856,2862),[67, 71, 153, 157]⟩,
  ⟨(3051,3061),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3071,3081),[28, 54, 122, 141]⟩,
  ⟨(3105,3111),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3125,3131),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3402,3412),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3422,3432),[88, 92, 174, 178]⟩,
  ⟨(3456,3462),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3476,3482),[62, 76, 148, 162]⟩,
  ⟨(3685,3697),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3705,3717),[79, 98, 165, 184]⟩,
  ⟨(3739,3747),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3759,3767),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2239
