module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1833
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(316, 312), (316, 312), (316, 312), (316, 312), (184, 188), (184, 188), (192, 188), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (299, 300), (316, 312), (316, 312), (323, 324), (323, 324), (323, 324), (323, 324), (323, 324), (323, 324)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1248,1264),[57, 100, 143]⟩,
  ⟨(1567,1572),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1842,1848),[8, 19, 31]⟩,
  ⟨(1921,1924),[1, 29, 102, 123]⟩,
  ⟨(1924,1929),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1938,1944),[56]⟩,
  ⟨(2244,2248),[11, 16, 110, 114]⟩,
  ⟨(2248,2252),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2488,2496),[27, 39, 48]⟩,
  ⟨(2548,2553),[59, 80, 145, 166]⟩,
  ⟨(2548,2561),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2763,2772),[25, 34]⟩,
  ⟨(2842,2848),[4, 23, 105, 119]⟩,
  ⟨(2848,2850),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2872,2876),[67, 71, 153, 157]⟩,
  ⟨(2872,2884),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2890,2896),[41, 46, 131, 135]⟩,
  ⟨(2896,2898),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(3165,3172),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3172,3173),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3213,3220),[28, 54, 122, 141]⟩,
  ⟨(3220,3221),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3472,3474),[62, 76, 148, 162]⟩,
  ⟨(3472,3482),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3520,3522),[88, 92, 174, 178]⟩,
  ⟨(3520,3530),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3796,3797),[66, 74, 86, 93, 152, 160, 172, 179]⟩,
  ⟨(3796,3805),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3844,3845),[79, 98, 165, 184]⟩,
  ⟨(3844,3853),[94, 99, 132, 137, 139, 142, 175, 182]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1833
