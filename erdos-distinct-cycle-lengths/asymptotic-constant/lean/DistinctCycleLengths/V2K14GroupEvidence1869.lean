module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1869
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 295), (298, 295), (225, 228), (298, 295), (274, 278), (298, 295), (298, 295), (298, 295), (298, 295), (225, 228), (225, 228), (288, 289), (298, 295), (298, 295), (274, 278), (274, 278), (298, 295), (298, 295), (298, 295), (288, 289), (288, 289)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1144,1146),[28, 43, 146]⟩,
  ⟨(1168,1172),[1, 13, 15]⟩,
  ⟨(1636,1642),[6, 14, 90]⟩,
  ⟨(1736,1740),[65, 109, 131]⟩,
  ⟨(1758,1768),[11, 17, 27]⟩,
  ⟨(1770,1788),[25, 87]⟩,
  ⟨(2190,2192),[36, 46, 49, 55, 68, 77, 112, 115, 150]⟩,
  ⟨(2214,2218),[0, 2, 4, 5, 8, 16, 96, 102, 106]⟩,
  ⟨(2226,2238),[3, 10, 18, 93, 99, 105]⟩,
  ⟨(2766,2770),[29, 30, 37, 44, 45, 47, 48, 51, 52, 56, 58, 62, 66, 67, 74, 78, 80, 84, 113, 114, 117, 118, 124, 128, 148, 149, 152]⟩,
  ⟨(2782,2786),[31, 34, 53, 57, 61, 71, 75, 83, 121, 123, 127, 136, 140, 147, 154]⟩,
  ⟨(2804,2814),[9, 12, 19, 20, 23, 24, 26, 88, 89, 91, 92, 94, 95, 100, 104]⟩,
  ⟨(2816,2834),[22, 97, 101]⟩,
  ⟨(3360,3362),[33, 35, 38, 41, 42, 50, 54, 59, 60, 63, 64, 69, 70, 72, 73, 76, 82, 86, 110, 111, 116, 122, 125, 126, 129, 132, 133, 134, 135, 137, 141, 153, 155, 156, 159, 160]⟩,
  ⟨(3372,3382),[40, 79, 119, 138, 142, 158]⟩,
  ⟨(3394,3410),[7, 21, 98, 103, 107, 108]⟩,
  ⟨(3950,3958),[32, 39, 81, 85, 120, 130, 139, 143, 144, 145, 151, 157]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1869
