module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1853
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 318), (316, 318), (316, 318), (316, 318), (203, 199), (203, 199), (183, 179), (311, 309), (311, 309), (311, 309), (311, 309), (311, 309), (311, 309), (316, 318), (316, 318), (281, 286), (281, 286), (281, 286), (281, 286), (281, 286), (281, 286)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1264,1272),[57, 100, 143]⟩,
  ⟨(1465,1476),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1686,1716),[56]⟩,
  ⟨(1806,1808),[8, 19, 31]⟩,
  ⟨(1918,1921),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1938,1941),[1, 29, 102, 123]⟩,
  ⟨(2202,2204),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2222,2224),[11, 16, 110, 114]⟩,
  ⟨(2368,2380),[27, 39, 48]⟩,
  ⟨(2553,2554),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2573,2574),[59, 80, 145, 166]⟩,
  ⟨(2709,2712),[25, 34]⟩,
  ⟨(2764,2776),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2784,2796),[41, 46, 131, 135]⟩,
  ⟨(2822,2824),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2834,2840),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2842,2844),[4, 23, 105, 119]⟩,
  ⟨(2854,2860),[67, 71, 153, 157]⟩,
  ⟨(3045,3062),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3065,3082),[28, 54, 122, 141]⟩,
  ⟨(3105,3108),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3125,3128),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3396,3412),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3416,3432),[88, 92, 174, 178]⟩,
  ⟨(3456,3458),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3476,3478),[62, 76, 148, 162]⟩,
  ⟨(3677,3698),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3697,3718),[79, 98, 165, 184]⟩,
  ⟨(3737,3744),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3757,3764),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1853
