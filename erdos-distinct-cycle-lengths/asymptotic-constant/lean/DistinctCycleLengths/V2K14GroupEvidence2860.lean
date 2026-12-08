module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2860
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 304), (316, 322), (297, 296), (305, 304), (172, 174), (200, 202), (200, 202), (318, 318), (318, 318), (299, 292), (299, 292), (318, 318), (318, 318), (316, 322), (297, 296), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301), (300, 301)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1200,1204),[57]⟩,
  ⟨(1226,1236),[143]⟩,
  ⟨(1242,1252),[100]⟩,
  ⟨(1487,1498),[13, 44]⟩,
  ⟨(1536,1539),[6, 18, 40, 50]⟩,
  ⟨(1800,1806),[56]⟩,
  ⟨(1822,1834),[8, 31]⟩,
  ⟨(1872,1874),[19]⟩,
  ⟨(1910,1913),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1930,1933),[0, 7, 144, 150]⟩,
  ⟨(2210,2214),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2230,2234),[5, 43, 149, 176]⟩,
  ⟨(2424,2434),[27, 48]⟩,
  ⟨(2472,2476),[39]⟩,
  ⟨(2504,2505),[59, 80, 145, 166]⟩,
  ⟨(2540,2541),[58, 64, 101, 107]⟩,
  ⟨(2542,2557),[104, 113, 147, 156]⟩,
  ⟨(2759,2770),[25, 34]⟩,
  ⟨(2798,2808),[9, 30, 65, 81]⟩,
  ⟨(2804,2806),[67, 71, 153, 157]⟩,
  ⟨(2810,2816),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2830,2836),[14, 51, 155, 181]⟩,
  ⟨(2840,2842),[63, 90, 106, 133]⟩,
  ⟨(2842,2858),[103, 128, 146, 171]⟩,
  ⟨(2846,2850),[4, 23, 105, 119]⟩,
  ⟨(2866,2870),[17, 33, 158, 169]⟩,
  ⟨(3099,3108),[12, 24, 35, 45, 68, 77, 84, 91]⟩,
  ⟨(3110,3117),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3130,3137),[49, 55, 180, 185]⟩,
  ⟨(3146,3151),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3166,3171),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3404,3408),[88, 92, 174, 178]⟩,
  ⟨(3440,3442),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3440,3444),[69, 95, 112, 138]⟩,
  ⟨(3442,3460),[118, 140, 161, 183]⟩,
  ⟨(3476,3478),[72, 83, 115, 126]⟩,
  ⟨(3704,3709),[79, 98, 165, 184]⟩,
  ⟨(3740,3743),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3740,3745),[94, 99, 137, 142]⟩,
  ⟨(3742,3761),[132, 139, 175, 182]⟩,
  ⟨(3776,3779),[73, 78, 82, 87, 116, 121, 125, 130]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2860
