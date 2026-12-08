module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1823
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 294), (296, 294), (296, 294), (296, 294), (225, 223), (213, 211), (213, 211), (295, 296), (295, 296), (303, 304), (303, 304), (303, 304), (303, 304), (296, 294), (296, 294), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1176,1184),[57, 100, 143]⟩,
  ⟨(1463,1468),[18, 40]⟩,
  ⟨(1479,1484),[6, 13, 44, 50]⟩,
  ⟨(1746,1752),[56]⟩,
  ⟨(1778,1784),[19, 31]⟩,
  ⟨(1794,1800),[8]⟩,
  ⟨(1910,1915),[0, 7, 144, 150]⟩,
  ⟨(1914,1919),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(2202,2206),[5, 43, 149, 176]⟩,
  ⟨(2206,2210),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2360,2368),[27, 39]⟩,
  ⟨(2376,2384),[48]⟩,
  ⟨(2498,2507),[58, 64, 101, 107]⟩,
  ⟨(2502,2511),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2675,2684),[25, 34]⟩,
  ⟨(2786,2788),[14, 51, 155, 181]⟩,
  ⟨(2790,2792),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2790,2798),[63, 90, 106, 133]⟩,
  ⟨(2794,2796),[17, 33, 158, 169]⟩,
  ⟨(2794,2802),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(2814,2816),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(3078,3079),[49, 55, 180, 185]⟩,
  ⟨(3082,3083),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3086,3087),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3106,3107),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3374,3380),[69, 95, 112, 138]⟩,
  ⟨(3378,3384),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3382,3388),[72, 83, 115, 126]⟩,
  ⟨(3402,3408),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3666,3671),[94, 99, 137, 142]⟩,
  ⟨(3670,3675),[79, 98, 132, 139, 165, 175, 182, 184]⟩,
  ⟨(3674,3679),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3694,3699),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1823
