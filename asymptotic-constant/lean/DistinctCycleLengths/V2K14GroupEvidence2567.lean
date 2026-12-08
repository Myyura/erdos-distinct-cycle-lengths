module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2567
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 292), (271, 274), (271, 274), (271, 274), (271, 274), (271, 250), (271, 274), (271, 274), (271, 274), (271, 274), (271, 274), (271, 274), (271, 274), (296, 292), (296, 292), (296, 268), (271, 274), (271, 274), (296, 292), (296, 292), (296, 292)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1134),[51, 76, 136]⟩,
  ⟨(1132,1134),[0, 2, 5, 94]⟩,
  ⟨(1632,1676),[118]⟩,
  ⟨(1656,1676),[50, 52]⟩,
  ⟨(1676,1680),[1, 4, 75, 95]⟩,
  ⟨(1894,1897),[6]⟩,
  ⟨(1897,1918),[14]⟩,
  ⟨(2180,2218),[28]⟩,
  ⟨(2204,2218),[49, 53, 117]⟩,
  ⟨(2218,2228),[3, 74, 96]⟩,
  ⟨(2454,2489),[40, 41, 42, 44, 77, 127]⟩,
  ⟨(2478,2489),[7, 8, 9, 10, 11, 12, 32, 33, 34, 36, 64, 65, 66, 68, 85, 98, 99, 100, 102, 119, 145]⟩,
  ⟨(2489,2502),[15, 16, 17, 18, 19, 20, 56, 57, 58, 60, 106, 107, 108, 110, 137]⟩,
  ⟨(2728,2760),[29]⟩,
  ⟨(2752,2760),[25, 48, 54, 116]⟩,
  ⟨(2760,2776),[73, 97]⟩,
  ⟨(3038,3081),[43, 45, 46, 47, 78, 79, 80, 81, 82, 83, 128, 129, 130, 131, 132, 133, 154, 155, 156, 158]⟩,
  ⟨(3062,3081),[13, 35, 37, 38, 39, 67, 69, 70, 71, 86, 87, 88, 89, 90, 91, 101, 103, 104, 105, 120, 121, 122, 123, 124, 125, 146, 147, 148, 149, 150, 151, 162, 163, 164, 166]⟩,
  ⟨(3081,3086),[21, 59, 61, 62, 63, 109, 111, 112, 113, 138, 139, 140, 141, 142, 143]⟩,
  ⟨(3276,3302),[30]⟩,
  ⟨(3300,3302),[23, 26, 55, 115, 135]⟩,
  ⟨(3302,3324),[72]⟩,
  ⟨(3622,3673),[84, 134, 157, 159, 160, 161]⟩,
  ⟨(3646,3673),[92, 126, 152, 165, 167, 168, 169]⟩,
  ⟨(3670,3673),[144]⟩,
  ⟨(3824,3844),[31, 93]⟩,
  ⟨(3844,3848),[22, 24, 27, 114]⟩,
  ⟨(3844,3872),[153]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 170 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 170 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2567
