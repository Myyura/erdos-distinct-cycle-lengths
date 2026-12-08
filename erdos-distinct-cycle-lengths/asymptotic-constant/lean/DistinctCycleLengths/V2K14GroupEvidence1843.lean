module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1843
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(319, 315), (319, 315), (319, 315), (319, 315), (196, 196), (192, 192), (192, 192), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (319, 315), (319, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315), (314, 315)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1260,1276),[57, 100, 143]⟩,
  ⟨(1514,1519),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1772,1778),[8, 19, 31]⟩,
  ⟨(1884,1890),[56]⟩,
  ⟨(1903,1908),[0, 7, 144, 150]⟩,
  ⟨(1907,1912),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(2218,2222),[5, 43, 149, 176]⟩,
  ⟨(2222,2226),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2400,2408),[27, 39, 48]⟩,
  ⟨(2533,2546),[58, 64, 101, 107]⟩,
  ⟨(2537,2550),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2658,2667),[25, 34]⟩,
  ⟨(2792,2794),[17, 33, 158, 169]⟩,
  ⟨(2796,2798),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2848,2850),[14, 51, 155, 181]⟩,
  ⟨(2848,2860),[63, 90, 106, 133]⟩,
  ⟨(2852,2854),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2852,2864),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3107,3108),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3111,3112),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3163,3164),[49, 55, 180, 185]⟩,
  ⟨(3167,3168),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3422,3432),[72, 83, 115, 126]⟩,
  ⟨(3426,3436),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3478,3488),[69, 95, 112, 138]⟩,
  ⟨(3482,3492),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3737,3746),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3741,3750),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3793,3802),[94, 99, 137, 142]⟩,
  ⟨(3797,3806),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1843
