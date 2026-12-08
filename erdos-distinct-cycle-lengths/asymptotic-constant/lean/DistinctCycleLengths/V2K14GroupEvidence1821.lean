module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1821
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 311), (307, 311), (307, 311), (307, 311), (189, 185), (189, 185), (169, 165), (326, 324), (326, 324), (326, 324), (326, 324), (326, 324), (326, 324), (307, 311), (307, 311), (282, 285), (282, 285), (282, 285), (282, 285), (282, 285), (282, 285)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1244),[57, 100, 143]⟩,
  ⟨(1498,1503),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1692,1710),[56]⟩,
  ⟨(1866,1868),[8, 19, 31]⟩,
  ⟨(1905,1906),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1925,1926),[1, 29, 102, 123]⟩,
  ⟨(2188,2190),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2208,2210),[11, 16, 110, 114]⟩,
  ⟨(2432,2436),[27, 39, 48]⟩,
  ⟨(2520,2527),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2540,2547),[59, 80, 145, 166]⟩,
  ⟨(2752,2760),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2772,2780),[41, 46, 131, 135]⟩,
  ⟨(2799,2802),[25, 34]⟩,
  ⟨(2802,2812),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2822,2832),[67, 71, 153, 157]⟩,
  ⟨(2838,2840),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2858,2860),[4, 23, 105, 119]⟩,
  ⟨(3034,3045),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3054,3065),[28, 54, 122, 141]⟩,
  ⟨(3122,3123),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3142,3143),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3366,3382),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3386,3402),[88, 92, 174, 178]⟩,
  ⟨(3454,3460),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3474,3480),[62, 76, 148, 162]⟩,
  ⟨(3648,3667),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3668,3687),[79, 98, 165, 184]⟩,
  ⟨(3736,3745),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3756,3765),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1821
