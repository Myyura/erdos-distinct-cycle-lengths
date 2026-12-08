module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2235
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 285), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (271, 270), (292, 285), (292, 285), (292, 285), (271, 270), (271, 270), (292, 285), (292, 285), (292, 285)]
def word : Nat → Nat := fun i => (masks1_127[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1126),[0, 2, 5, 52, 77, 95, 137]⟩,
  ⟨(1650,1668),[1, 4, 51, 53, 76, 96, 119]⟩,
  ⟨(2175,2189),[6, 7, 8, 10, 14, 15, 16, 18, 33, 41, 57, 65, 99, 107]⟩,
  ⟨(2190,2210),[3, 29, 50, 54, 75, 97, 118]⟩,
  ⟨(2730,2752),[26, 30, 49, 55, 74, 98, 117]⟩,
  ⟨(2745,2773),[9, 11, 12, 13, 17, 19, 20, 21, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 58, 59, 60, 61, 62, 63, 66, 67, 68, 69, 70, 71, 78, 79, 80, 82, 86, 87, 88, 90, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 120, 121, 122, 124, 128, 129, 130, 132, 138, 139, 140, 142, 146, 147, 148, 150, 155, 163]⟩,
  ⟨(3270,3294),[24, 27, 31, 56, 73, 116, 136]⟩,
  ⟨(3315,3357),[40, 48, 64, 72, 81, 83, 84, 85, 89, 91, 92, 93, 106, 114, 123, 125, 126, 127, 131, 133, 134, 135, 141, 143, 144, 145, 149, 151, 152, 153, 156, 157, 158, 159, 160, 161, 164, 165, 166, 167, 168, 169]⟩,
  ⟨(3780,3794),[22]⟩,
  ⟨(3810,3836),[23, 25, 28, 32, 94, 115, 154]⟩,
  ⟨(3885,3941),[162, 170]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7ffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 171 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x7ffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 171 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2235
