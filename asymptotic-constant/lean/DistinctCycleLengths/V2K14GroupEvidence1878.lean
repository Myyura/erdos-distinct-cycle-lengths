module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1878
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 307), (318, 314), (318, 314), (298, 307), (211, 214), (211, 214), (211, 214), (301, 289), (301, 289), (282, 283), (282, 283), (282, 283), (282, 283), (318, 314), (318, 314), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1232,1242),[57, 100]⟩,
  ⟨(1256,1272),[143]⟩,
  ⟨(1458,1463),[6, 13, 44, 50]⟩,
  ⟨(1475,1496),[18, 40]⟩,
  ⟨(1724,1730),[8]⟩,
  ⟨(1742,1762),[19, 31]⟩,
  ⟨(1788,1794),[56]⟩,
  ⟨(1919,1920),[1, 3, 15, 29, 61, 70, 102, 123]⟩,
  ⟨(1920,1921),[0, 7, 144, 150]⟩,
  ⟨(2217,2219),[2, 11, 16, 36, 60, 85, 110, 114]⟩,
  ⟨(2218,2220),[5, 43, 149, 176]⟩,
  ⟨(2320,2328),[48]⟩,
  ⟨(2340,2358),[27, 39]⟩,
  ⟨(2516,2535),[58, 64, 101, 107]⟩,
  ⟨(2548,2555),[59, 80, 104, 113, 145, 147, 156, 166]⟩,
  ⟨(2607,2624),[25, 34]⟩,
  ⟨(2781,2785),[4, 9, 23, 30, 65, 81, 105, 119]⟩,
  ⟨(2798,2820),[17, 33, 158, 169]⟩,
  ⟨(2813,2817),[22, 41, 46, 53, 75, 97, 131, 135]⟩,
  ⟨(2814,2818),[14, 51, 155, 181]⟩,
  ⟨(2814,2834),[63, 90, 106, 133]⟩,
  ⟨(2847,2853),[67, 71, 103, 128, 146, 153, 157, 171]⟩,
  ⟨(3079,3084),[10, 12, 21, 24, 35, 37, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136]⟩,
  ⟨(3097,3118),[20, 26, 32, 38, 159, 164, 168, 173]⟩,
  ⟨(3111,3116),[28, 42, 52, 54, 89, 96, 122, 141]⟩,
  ⟨(3112,3117),[49, 55, 180, 185]⟩,
  ⟨(3410,3432),[69, 95, 112, 138]⟩,
  ⟨(3412,3416),[72, 83, 115, 126]⟩,
  ⟨(3413,3417),[62, 76, 108, 124, 148, 151, 162, 167]⟩,
  ⟨(3445,3449),[88, 92, 118, 140, 161, 174, 178, 183]⟩,
  ⟨(3708,3731),[94, 99, 137, 142]⟩,
  ⟨(3711,3714),[73, 78, 82, 87, 116, 121, 125, 130]⟩,
  ⟨(3712,3715),[66, 74, 86, 93, 111, 120, 127, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩,
  ⟨(3744,3747),[79, 98, 132, 139, 165, 175, 182, 184]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1878
