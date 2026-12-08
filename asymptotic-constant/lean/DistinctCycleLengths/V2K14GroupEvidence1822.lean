module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1822
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(315, 319), (315, 319), (315, 319), (315, 319), (181, 177), (181, 177), (161, 157), (322, 320), (322, 320), (322, 320), (322, 320), (322, 320), (322, 320), (315, 319), (315, 319), (288, 291), (288, 291), (288, 291), (288, 291), (288, 291), (288, 291)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1260,1276),[57, 100, 143]⟩,
  ⟨(1508,1513),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1728,1746),[56]⟩,
  ⟨(1862,1864),[8, 19, 31]⟩,
  ⟨(1903,1904),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1923,1924),[1, 29, 102, 123]⟩,
  ⟨(2192,2194),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2212,2214),[11, 16, 110, 114]⟩,
  ⟨(2440,2444),[27, 39, 48]⟩,
  ⟨(2534,2541),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2554,2561),[59, 80, 145, 166]⟩,
  ⟨(2768,2776),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2788,2796),[41, 46, 131, 135]⟩,
  ⟨(2793,2796),[25, 34]⟩,
  ⟨(2822,2832),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2834,2836),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2842,2852),[67, 71, 153, 157]⟩,
  ⟨(2854,2856),[4, 23, 105, 119]⟩,
  ⟨(3056,3067),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3076,3087),[28, 54, 122, 141]⟩,
  ⟨(3124,3125),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3144,3145),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3398,3414),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3418,3434),[88, 92, 174, 178]⟩,
  ⟨(3466,3472),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3486,3492),[62, 76, 148, 162]⟩,
  ⟨(3686,3705),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3706,3725),[79, 98, 165, 184]⟩,
  ⟨(3754,3763),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3774,3783),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1822
