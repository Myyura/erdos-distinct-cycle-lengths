module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2994
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 308), (309, 308), (309, 308), (309, 308), (218, 220), (218, 220), (230, 240), (285, 284), (285, 284), (285, 284), (285, 284), (285, 284), (285, 284), (309, 308), (309, 308), (297, 296), (297, 296), (297, 296), (297, 296), (297, 296), (297, 296)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1236),[57, 100, 143]⟩,
  ⟨(1456,1461),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1728,1734),[8, 19, 31]⟩,
  ⟨(1776,1782),[56]⟩,
  ⟨(1920,1921),[1, 29, 102, 123]⟩,
  ⟨(1933,1940),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(2216,2218),[11, 16, 110, 114]⟩,
  ⟨(2230,2236),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2320,2328),[27, 39, 48]⟩,
  ⟨(2536,2539),[59, 80, 145, 166]⟩,
  ⟨(2551,2556),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2592,2601),[25, 34]⟩,
  ⟨(2784,2788),[4, 23, 105, 119]⟩,
  ⟨(2800,2804),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2808,2812),[41, 46, 131, 135]⟩,
  ⟨(2824,2828),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2832,2836),[67, 71, 153, 157]⟩,
  ⟨(2848,2852),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(3080,3085),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3097,3100),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3104,3109),[28, 54, 122, 141]⟩,
  ⟨(3121,3124),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3400,3406),[62, 76, 148, 162]⟩,
  ⟨(3418,3420),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3424,3430),[88, 92, 174, 178]⟩,
  ⟨(3442,3444),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3696,3703),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3715,3716),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3720,3727),[79, 98, 165, 184]⟩,
  ⟨(3739,3740),[94, 99, 132, 137, 139, 142, 175, 182]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2994
