module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1726
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(158, 154), (158, 154), (158, 154), (158, 154), (87, 92), (87, 92), (79, 86), (162, 160), (162, 160), (162, 160), (162, 160), (162, 160), (162, 160), (158, 154), (158, 154), (149, 148), (149, 148), (149, 148), (149, 148), (149, 148), (149, 148)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1264),[57, 100, 143]⟩,
  ⟨(1528,1542),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1776,1788),[56]⟩,
  ⟨(1872,1892),[8, 19, 31]⟩,
  ⟨(1908,1910),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1920,1926),[1, 29, 102, 123]⟩,
  ⟨(2204,2208),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2216,2224),[11, 16, 110, 114]⟩,
  ⟨(2464,2488),[27, 39, 48]⟩,
  ⟨(2524,2542),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2536,2558),[59, 80, 145, 166]⟩,
  ⟨(2796,2804),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2808,2820),[41, 46, 131, 135]⟩,
  ⟨(2808,2838),[25, 34]⟩,
  ⟨(2820,2840),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2832,2856),[67, 71, 153, 157]⟩,
  ⟨(2844,2856),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2856,2872),[4, 23, 105, 119]⟩,
  ⟨(3092,3102),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3104,3118),[28, 54, 122, 141]⟩,
  ⟨(3140,3154),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3152,3170),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3412,3436),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3424,3452),[88, 92, 174, 178]⟩,
  ⟨(3460,3488),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3472,3504),[62, 76, 148, 162]⟩,
  ⟨(3708,3734),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3720,3750),[79, 98, 165, 184]⟩,
  ⟨(3756,3786),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3768,3802),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1726
