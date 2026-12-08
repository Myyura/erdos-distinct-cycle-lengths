module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1868
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 296), (299, 296), (224, 227), (299, 296), (273, 277), (299, 296), (299, 296), (299, 296), (299, 296), (224, 227), (224, 227), (288, 289), (299, 296), (299, 296), (273, 277), (273, 277), (299, 296), (299, 296), (299, 296), (288, 289), (288, 289)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1144,1146),[28, 43, 146]⟩,
  ⟨(1170,1174),[1, 13, 15]⟩,
  ⟨(1638,1644),[6, 14, 90]⟩,
  ⟨(1738,1742),[65, 109, 131]⟩,
  ⟨(1762,1772),[11, 17, 27]⟩,
  ⟨(1776,1794),[25, 87]⟩,
  ⟨(2190,2192),[36, 46, 49, 55, 68, 77, 112, 115, 150]⟩,
  ⟨(2216,2220),[0, 2, 4, 5, 8, 16, 96, 102, 106]⟩,
  ⟨(2230,2242),[3, 10, 18, 93, 99, 105]⟩,
  ⟨(2766,2770),[29, 30, 37, 44, 45, 47, 48, 51, 52, 56, 58, 62, 66, 67, 74, 78, 80, 84, 113, 114, 117, 118, 124, 128, 148, 149, 152]⟩,
  ⟨(2784,2788),[31, 34, 53, 57, 61, 71, 75, 83, 121, 123, 127, 136, 140, 147, 154]⟩,
  ⟨(2808,2818),[9, 12, 19, 20, 23, 24, 26, 88, 89, 91, 92, 94, 95, 100, 104]⟩,
  ⟨(2822,2840),[22, 97, 101]⟩,
  ⟨(3362,3364),[33, 35, 38, 41, 42, 50, 54, 59, 60, 63, 64, 69, 70, 72, 73, 76, 82, 86, 110, 111, 116, 122, 125, 126, 129, 132, 133, 134, 135, 137, 141, 153, 155, 156, 159, 160]⟩,
  ⟨(3376,3386),[40, 79, 119, 138, 142, 158]⟩,
  ⟨(3400,3416),[7, 21, 98, 103, 107, 108]⟩,
  ⟨(3954,3962),[32, 39, 81, 85, 120, 130, 139, 143, 144, 145, 151, 157]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 161 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1ffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 161 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1868
