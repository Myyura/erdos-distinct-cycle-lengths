module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1825
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 304), (307, 304), (307, 304), (307, 304), (193, 190), (183, 186), (183, 186), (313, 312), (313, 312), (313, 312), (313, 312), (313, 312), (313, 312), (307, 304), (307, 304), (326, 329), (326, 329), (326, 329), (326, 329), (326, 329), (326, 329)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1216,1228),[57, 100, 143]⟩,
  ⟨(1604,1611),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1904,1906),[8, 19, 31]⟩,
  ⟨(1932,1933),[0, 7, 144, 150]⟩,
  ⟨(1937,1942),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1956,1974),[56]⟩,
  ⟨(2258,2262),[5, 43, 149, 176]⟩,
  ⟨(2266,2268),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2541,2546),[58, 64, 101, 107]⟩,
  ⟨(2545,2556),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2556,2564),[27, 39, 48]⟩,
  ⟨(2856,2859),[25, 34]⟩,
  ⟨(2870,2872),[63, 90, 106, 133]⟩,
  ⟨(2874,2882),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2884,2886),[17, 33, 158, 169]⟩,
  ⟨(2890,2894),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2910,2920),[14, 51, 155, 181]⟩,
  ⟨(2920,2924),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(3210,3215),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3219,3220),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3236,3249),[49, 55, 180, 185]⟩,
  ⟨(3246,3253),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3494,3498),[72, 83, 115, 126]⟩,
  ⟨(3498,3508),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3524,3528),[69, 95, 112, 138]⟩,
  ⟨(3532,3534),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3823,3824),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3827,3834),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3850,3857),[94, 99, 137, 142]⟩,
  ⟨(3860,3861),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1825
