module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2308
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 301), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (268, 273), (298, 301), (298, 301), (298, 301), (268, 273), (268, 273), (298, 301), (298, 301), (298, 301)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1148),[0, 2, 5, 51, 76, 94, 136]⟩,
  ⟨(1668,1694),[1, 4, 50, 52, 75, 95, 118]⟩,
  ⟨(1876,1911),[6, 14]⟩,
  ⟨(2204,2240),[3, 28, 49, 53, 74, 96, 117]⟩,
  ⟨(2472,2513),[7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 32, 33, 34, 36, 40, 41, 42, 44, 56, 57, 58, 60, 64, 65, 66, 68, 77, 85, 98, 99, 100, 102, 106, 107, 108, 110, 119, 127, 137, 145]⟩,
  ⟨(2740,2786),[25, 29, 48, 54, 73, 97, 116]⟩,
  ⟨(3068,3115),[13, 21, 35, 37, 38, 39, 43, 45, 46, 47, 59, 61, 62, 63, 67, 69, 70, 71, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 91, 101, 103, 104, 105, 109, 111, 112, 113, 120, 121, 122, 123, 124, 125, 128, 129, 130, 131, 132, 133, 138, 139, 140, 141, 142, 143, 146, 147, 148, 149, 150, 151, 154, 155, 156, 158, 162, 163, 164, 166]⟩,
  ⟨(3276,3332),[23, 26, 30, 55, 72, 115, 135]⟩,
  ⟨(3664,3717),[84, 92, 126, 134, 144, 152, 157, 159, 160, 161, 165, 167, 168, 169]⟩,
  ⟨(3812,3878),[22, 24, 27, 31, 93, 114, 153]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2308
