module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2550
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (302, 285), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (292, 295), (302, 285), (304, 295), (292, 295), (292, 295)]
def word : Nat → Nat := fun i => (masks1_90[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1168,1180),[0, 28]⟩,
  ⟨(1750,1772),[7, 46]⟩,
  ⟨(1752,1770),[1, 2, 14, 36, 50, 52, 98, 115, 152, 164]⟩,
  ⟨(1760,1774),[3, 6, 11, 47, 54, 55, 163, 187]⟩,
  ⟨(2336,2360),[15, 16, 37, 38, 51, 53, 99, 100, 113, 116, 125, 142, 176, 188]⟩,
  ⟨(2340,2356),[8, 10, 24, 29, 43, 45, 105, 106, 132, 133]⟩,
  ⟨(2350,2358),[4, 5, 25, 33, 61, 96, 155, 170]⟩,
  ⟨(2920,2950),[65, 67, 85, 87, 101, 114, 126, 127, 140, 143, 153, 154, 165, 166]⟩,
  ⟨(2930,2940),[9, 21, 23, 30, 32, 44, 58, 59, 91, 92, 159, 162, 183, 186]⟩,
  ⟨(2940,2942),[12, 13, 17, 20, 39, 42, 48, 49, 56, 57, 62, 63, 76, 81, 94, 97, 102, 103, 109, 111, 117, 118, 136, 138, 156, 158, 167, 169, 173, 179, 194, 197]⟩,
  ⟨(3504,3540),[66, 68, 86, 88, 128, 141, 177, 178, 189, 190]⟩,
  ⟨(3520,3524),[22, 31, 60, 71, 72, 78, 79, 93, 107, 108, 120, 121, 122, 134, 135, 147, 148, 149, 160, 161, 172, 184, 185, 195]⟩,
  ⟨(3526,3530),[18, 19, 26, 27, 34, 35, 40, 41, 64, 69, 70, 74, 77, 82, 83, 89, 90, 95, 104, 110, 112, 119, 123, 129, 130, 137, 139, 144, 145, 150, 157, 168, 174, 175, 180, 182, 191, 193, 198, 199]⟩,
  ⟨(4108,4110),[73, 80, 171, 196]⟩,
  ⟨(4110,4120),[75, 84, 124, 131, 146, 151, 181, 192]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 200 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 200 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2550
