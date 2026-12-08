module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1820
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(306, 308), (306, 308), (306, 308), (306, 308), (180, 176), (180, 176), (184, 184), (318, 316), (318, 316), (318, 316), (318, 316), (318, 316), (318, 316), (306, 308), (306, 308), (309, 312), (309, 312), (309, 312), (309, 312), (309, 312), (309, 312)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1224,1232),[57, 100, 143]⟩,
  ⟨(1563,1568),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1854,1872),[56]⟩,
  ⟨(1888,1890),[8, 19, 31]⟩,
  ⟨(1912,1917),[1, 29, 102, 123]⟩,
  ⟨(1920,1921),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(2224,2226),[11, 16, 110, 114]⟩,
  ⟨(2230,2232),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2508,2512),[27, 39, 48]⟩,
  ⟨(2528,2529),[59, 80, 145, 166]⟩,
  ⟨(2533,2536),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2832,2835),[25, 34]⟩,
  ⟨(2838,2840),[67, 71, 153, 157]⟩,
  ⟨(2842,2848),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2844,2848),[41, 46, 131, 135]⟩,
  ⟨(2848,2856),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2856,2862),[4, 23, 105, 119]⟩,
  ⟨(2864,2866),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(3153,3160),[28, 54, 122, 141]⟩,
  ⟨(3157,3168),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3168,3171),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3175,3176),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3456,3464),[88, 92, 174, 178]⟩,
  ⟨(3460,3472),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3472,3474),[62, 76, 148, 162]⟩,
  ⟨(3478,3480),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3765,3776),[79, 98, 165, 184]⟩,
  ⟨(3769,3784),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3783,3784),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3787,3792),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1820
