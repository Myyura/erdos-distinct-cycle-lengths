module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1798
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 310), (307, 310), (307, 310), (307, 310), (197, 198), (197, 198), (197, 198), (311, 310), (311, 310), (311, 310), (311, 310), (311, 310), (311, 310), (307, 310), (307, 310), (288, 284), (288, 284), (288, 284), (288, 284), (288, 284), (288, 284)]
def word : Nat → Nat := fun i => (masks1_135[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1228,1240),[57, 100, 143]⟩,
  ⟨(1472,1486),[6, 13, 18, 40, 44, 50]⟩,
  ⟨(1704,1728),[56]⟩,
  ⟨(1808,1820),[8, 19, 31]⟩,
  ⟨(1918,1920),[0, 1, 3, 7, 15, 29, 61, 70, 102, 123, 144, 150]⟩,
  ⟨(2204,2206),[2, 5, 11, 16, 36, 43, 60, 85, 110, 114, 149, 176]⟩,
  ⟨(2376,2396),[27, 39, 48]⟩,
  ⟨(2532,2540),[58, 59, 64, 80, 101, 104, 107, 113, 145, 147, 156, 166]⟩,
  ⟨(2712,2730),[25, 34]⟩,
  ⟨(2772,2782),[14, 22, 41, 46, 51, 53, 75, 97, 131, 135, 155, 181]⟩,
  ⟨(2820,2824),[63, 67, 71, 90, 103, 106, 128, 133, 146, 153, 157, 171]⟩,
  ⟨(2824,2828),[4, 9, 17, 23, 30, 33, 65, 81, 105, 119, 158, 169]⟩,
  ⟨(3056,3070),[28, 42, 49, 52, 54, 55, 89, 96, 122, 141, 180, 185]⟩,
  ⟨(3108,3116),[10, 12, 20, 21, 24, 26, 32, 35, 37, 38, 45, 47, 68, 77, 84, 91, 109, 117, 129, 136, 159, 164, 168, 173]⟩,
  ⟨(3392,3396),[69, 88, 92, 95, 112, 118, 138, 140, 161, 174, 178, 183]⟩,
  ⟨(3442,3444),[62, 72, 76, 83, 108, 115, 124, 126, 148, 151, 162, 167]⟩,
  ⟨(3676,3684),[79, 94, 98, 99, 132, 137, 139, 142, 165, 175, 182, 184]⟩,
  ⟨(3728,3730),[66, 73, 74, 78, 82, 86, 87, 93, 111, 116, 120, 121, 125, 127, 130, 134, 152, 154, 160, 163, 170, 172, 177, 179]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1798
