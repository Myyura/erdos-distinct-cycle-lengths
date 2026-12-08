module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2776
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 300), (266, 273), (266, 268), (266, 273), (266, 268), (314, 316), (266, 268), (314, 316), (266, 268), (266, 268), (266, 268), (266, 268), (266, 268), (305, 300), (305, 300), (305, 300), (266, 268), (266, 268), (305, 300), (305, 300), (305, 300)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1142),[0, 2, 5, 51, 76]⟩,
  ⟨(1142,1146),[94]⟩,
  ⟨(1232,1238),[136]⟩,
  ⟨(1672,1674),[1, 4, 50, 75]⟩,
  ⟨(1674,1682),[95]⟩,
  ⟨(1768,1770),[118]⟩,
  ⟨(1770,1778),[52]⟩,
  ⟨(1910,1929),[6, 14]⟩,
  ⟨(2206,2208),[3, 49, 74]⟩,
  ⟨(2206,2218),[96]⟩,
  ⟨(2302,2304),[117]⟩,
  ⟨(2302,2314),[28, 53]⟩,
  ⟨(2520,2529),[7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 32, 33, 34, 36, 40, 41, 42, 44, 56, 57, 58, 60, 64, 65, 66, 68, 77, 85, 98, 99, 100, 102, 106, 107, 108, 110, 119, 127, 137, 145]⟩,
  ⟨(2738,2744),[48, 73]⟩,
  ⟨(2738,2754),[97]⟩,
  ⟨(2834,2840),[116]⟩,
  ⟨(2834,2850),[25, 29, 54]⟩,
  ⟨(3129,3130),[13, 21, 35, 37, 38, 39, 43, 45, 46, 47, 59, 61, 62, 63, 67, 69, 70, 71, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 101, 103, 104, 105, 109, 111, 112, 113, 120, 121, 122, 123, 124, 125, 128, 129, 130, 131, 132, 133, 138, 139, 140, 141, 142, 143, 146, 147, 148, 149, 150, 151, 154, 155, 156, 158, 162, 163, 164, 166]⟩,
  ⟨(3270,3280),[72]⟩,
  ⟨(3270,3290),[135]⟩,
  ⟨(3366,3376),[115]⟩,
  ⟨(3366,3386),[23, 26, 30, 55]⟩,
  ⟨(3729,3740),[84, 92, 126, 134, 144, 152, 157, 159, 160, 161, 165, 167, 168, 169]⟩,
  ⟨(3802,3826),[153]⟩,
  ⟨(3898,3912),[114]⟩,
  ⟨(3898,3922),[22, 24, 27, 31, 93]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2776
