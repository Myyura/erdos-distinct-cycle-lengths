module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2993
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(313, 315), (313, 315), (313, 315), (313, 315), (208, 208), (208, 208), (196, 196), (306, 302), (306, 302), (306, 302), (306, 302), (306, 302), (306, 302), (313, 315), (313, 315), (275, 278), (275, 278), (275, 278), (275, 278), (275, 278), (275, 278)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1252,1260),[57, 100, 143]⟩,
  ⟨(1437,1438),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1650,1668),[56]⟩,
  ⟨(1764,1774),[8, 19, 31]⟩,
  ⟨(1916,1917),[0, 3, 7, 15, 61, 70, 144, 150]⟩,
  ⟨(1928,1929),[1, 29, 102, 123]⟩,
  ⟨(2192,2194),[2, 5, 36, 43, 60, 85, 149, 176]⟩,
  ⟨(2204,2206),[11, 16, 110, 114]⟩,
  ⟨(2320,2324),[27, 39, 48]⟩,
  ⟨(2543,2546),[58, 64, 101, 104, 107, 113, 147, 156]⟩,
  ⟨(2555,2558),[59, 80, 145, 166]⟩,
  ⟨(2646,2661),[25, 34]⟩,
  ⟨(2742,2750),[14, 22, 51, 53, 75, 97, 155, 181]⟩,
  ⟨(2754,2762),[41, 46, 131, 135]⟩,
  ⟨(2798,2804),[9, 17, 30, 33, 65, 81, 158, 169]⟩,
  ⟨(2810,2816),[4, 23, 105, 119]⟩,
  ⟨(2818,2824),[63, 90, 103, 106, 128, 133, 146, 171]⟩,
  ⟨(2830,2836),[67, 71, 153, 157]⟩,
  ⟨(3017,3028),[42, 49, 52, 55, 89, 96, 180, 185]⟩,
  ⟨(3029,3040),[28, 54, 122, 141]⟩,
  ⟨(3076,3079),[12, 20, 24, 26, 32, 35, 38, 45, 68, 77, 84, 91, 159, 164, 168, 173]⟩,
  ⟨(3088,3091),[10, 21, 37, 47, 109, 117, 129, 136]⟩,
  ⟨(3368,3380),[69, 95, 112, 118, 138, 140, 161, 183]⟩,
  ⟨(3380,3392),[88, 92, 174, 178]⟩,
  ⟨(3428,3430),[72, 83, 108, 115, 124, 126, 151, 167]⟩,
  ⟨(3440,3442),[62, 76, 148, 162]⟩,
  ⟨(3643,3658),[94, 99, 132, 137, 139, 142, 175, 182]⟩,
  ⟨(3655,3670),[79, 98, 165, 184]⟩,
  ⟨(3705,3706),[73, 78, 82, 87, 111, 116, 120, 121, 125, 127, 130, 134, 154, 163, 170, 177]⟩,
  ⟨(3717,3718),[66, 74, 86, 93, 152, 160, 172, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2993
