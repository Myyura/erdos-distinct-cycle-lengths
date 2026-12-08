module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1855
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 308), (309, 308), (309, 308), (309, 308), (217, 219), (217, 219), (227, 237), (285, 284), (285, 284), (285, 284), (285, 284), (285, 284), (285, 284), (309, 308), (309, 308), (297, 296), (297, 296), (297, 296), (297, 296), (297, 296), (297, 296)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1236),[57, 100, 143]⟩,
  ⟨(1456,1461),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1728,1734),[8, 19, 31]⟩,
  ⟨(1776,1782),[56]⟩,
  ⟨(1918,1919),[1, 29, 102, 123]⟩,
  ⟨(1929,1936),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(2214,2216),[11, 16, 110, 114]⟩,
  ⟨(2226,2232),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2320,2328),[27, 39, 48]⟩,
  ⟨(2534,2537),[59, 80, 145, 166]⟩,
  ⟨(2547,2552),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2592,2601),[25, 34]⟩,
  ⟨(2782,2786),[4, 23, 105, 119]⟩,
  ⟨(2796,2800),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2806,2810),[41, 46, 131, 135]⟩,
  ⟨(2820,2824),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2830,2834),[67, 71, 153, 157]⟩,
  ⟨(2844,2848),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(3078,3083),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3093,3096),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3102,3107),[28, 54, 122, 141]⟩,
  ⟨(3117,3120),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3398,3404),[62, 76, 148, 162]⟩,
  ⟨(3414,3416),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3422,3428),[88, 92, 174, 178]⟩,
  ⟨(3438,3440),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3694,3701),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3711,3712),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3718,3725),[79, 98, 165, 184]⟩,
  ⟨(3735,3736),[94, 99, 132, 137, 139, 142, 175, 182]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1855
