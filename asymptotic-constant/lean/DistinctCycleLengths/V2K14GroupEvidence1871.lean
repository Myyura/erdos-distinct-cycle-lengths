module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1871
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 300), (304, 300), (227, 232), (304, 300), (276, 282), (304, 300), (304, 300), (304, 300), (304, 300), (227, 232), (227, 232), (292, 294), (304, 300), (304, 300), (276, 282), (276, 282), (304, 300), (304, 300), (304, 300), (292, 294), (292, 294)]
def word : Nat → Nat := fun i => (masks1_110[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1164),[28, 43, 146]⟩,
  ⟨(1188,1192),[1, 13, 15]⟩,
  ⟨(1664,1670),[6, 14, 90]⟩,
  ⟨(1764,1768),[65, 109, 131]⟩,
  ⟨(1788,1800),[11, 17, 27]⟩,
  ⟨(1800,1824),[25, 87]⟩,
  ⟨(2222,2228),[36, 46, 49, 55, 68, 77, 112, 115, 150]⟩,
  ⟨(2252,2254),[0, 2, 4, 5, 8, 16, 96, 102, 106]⟩,
  ⟨(2264,2278),[3, 10, 18, 93, 99, 105]⟩,
  ⟨(2806,2816),[29, 30, 37, 44, 45, 47, 48, 51, 52, 56, 58, 62, 66, 67, 74, 78, 80, 84, 113, 114, 117, 118, 124, 128, 148, 149, 152]⟩,
  ⟨(2828,2830),[31, 34, 53, 57, 61, 71, 75, 83, 121, 123, 127, 136, 140, 147, 154]⟩,
  ⟨(2852,2862),[9, 12, 19, 20, 23, 24, 26, 88, 89, 91, 92, 94, 95, 100, 104]⟩,
  ⟨(2864,2886),[22, 97, 101]⟩,
  ⟨(3414,3416),[33, 35, 38, 41, 42, 50, 54, 59, 60, 63, 64, 69, 70, 72, 73, 76, 82, 86, 110, 111, 116, 122, 125, 126, 129, 132, 133, 134, 135, 137, 141, 153, 155, 156, 159, 160]⟩,
  ⟨(3428,3438),[40, 79, 119, 138, 142, 158]⟩,
  ⟨(3452,3470),[7, 21, 98, 103, 107, 108]⟩,
  ⟨(4016,4022),[32, 39, 81, 85, 120, 130, 139, 143, 144, 145, 151, 157]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1871
