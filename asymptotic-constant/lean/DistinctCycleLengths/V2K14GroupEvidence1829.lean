module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1829
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 318), (330, 328), (330, 328), (299, 318), (179, 182), (175, 174), (175, 174), (325, 306), (325, 306), (303, 306), (303, 306), (303, 306), (303, 306), (330, 328), (330, 328), (307, 306), (307, 306), (307, 306), (307, 306), (307, 306), (307, 306)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1258,1292),[57, 100]⟩,
  ⟨(1312,1320),[143]⟩,
  ⟨(1527,1530),[6, 13, 44, 50]⟩,
  ⟨(1530,1571),[18, 40]⟩,
  ⟨(1826,1836),[8]⟩,
  ⟨(1836,1842),[56]⟩,
  ⟨(1836,1870),[19, 31]⟩,
  ⟨(1918,1920),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1922,1923),[0, 7, 144, 150]⟩,
  ⟨(2225,2226),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2228,2230),[5, 43, 149, 176]⟩,
  ⟨(2440,2448),[48]⟩,
  ⟨(2448,2484),[27, 39]⟩,
  ⟨(2521,2558),[58, 64, 101, 107]⟩,
  ⟨(2576,2578),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2754,2783),[25, 34]⟩,
  ⟨(2828,2864),[63, 90, 106, 133]⟩,
  ⟨(2831,2838),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2838,2839),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2840,2844),[14, 51, 155, 181]⟩,
  ⟨(2840,2880),[17, 33, 158, 169]⟩,
  ⟨(2882,2885),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3138,3144),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3144,3146),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3146,3151),[49, 55, 180, 185]⟩,
  ⟨(3146,3187),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3442,3476),[69, 95, 112, 138]⟩,
  ⟨(3476,3478),[72, 83, 115, 126]⟩,
  ⟨(3491,3494),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3494,3499),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3749,3782),[94, 99, 137, 142]⟩,
  ⟨(3782,3785),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3798,3800),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3800,3806),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1829
