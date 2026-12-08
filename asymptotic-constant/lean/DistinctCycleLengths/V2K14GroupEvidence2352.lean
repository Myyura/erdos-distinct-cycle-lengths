module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2352
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (228, 229), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302)]
def word : Nat → Nat := fun i => (masks1_53[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1432,1437),[107, 117]⟩,
  ⟨(1505,1510),[3, 14, 72, 83]⟩,
  ⟨(1733,1739),[112, 140]⟩,
  ⟨(1806,1812),[0, 1, 7, 20, 34, 56, 102]⟩,
  ⟨(2034,2041),[108, 109, 115, 144]⟩,
  ⟨(2107,2114),[4, 5, 6, 13, 15, 21, 28, 30, 36, 37, 62, 71, 88, 101]⟩,
  ⟨(2335,2343),[111, 120, 122, 124, 170, 185, 187, 204]⟩,
  ⟨(2408,2416),[9, 18, 44, 57, 58, 75, 95]⟩,
  ⟨(2636,2645),[127, 132, 158, 164, 172, 194, 199, 200]⟩,
  ⟨(2709,2718),[12, 16, 17, 29, 60, 84]⟩,
  ⟨(2937,2947),[113, 114, 118, 119, 121, 123, 129, 130, 134, 136, 137, 141, 142, 162, 166, 181]⟩,
  ⟨(3010,3020),[2, 8, 10, 19, 27, 32, 35, 39, 40, 41, 43, 49, 50, 64, 65, 74, 76, 77, 81, 86, 87, 94, 96, 97, 98, 103]⟩,
  ⟨(3238,3249),[110, 116, 126, 128, 133, 138, 139, 145, 146, 147, 153, 155, 159, 160, 161, 173, 180, 188, 189, 190, 192, 201]⟩,
  ⟨(3311,3322),[11, 22, 23, 31, 38, 47, 48, 55, 61, 63, 70, 73, 78, 79, 89, 90, 99, 100, 105, 106]⟩,
  ⟨(3539,3551),[125, 135, 143, 150, 156, 163, 168, 171, 176, 186, 197, 198, 203, 206]⟩,
  ⟨(3612,3624),[25, 26, 33, 42, 45, 51, 59, 66, 82, 92, 93]⟩,
  ⟨(3840,3853),[131, 148, 149, 154, 165, 174, 175, 177, 178, 179, 183, 184, 191, 193, 195, 202]⟩,
  ⟨(3913,3926),[24, 46, 53, 54, 68, 69, 85, 91]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x5fefffbffd7fde7ffffffffffefffffefff7ffefffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4141,4155),[151, 152, 157, 167, 169, 182, 196, 205]⟩,
  ⟨(4214,4228),[52, 67, 80, 104]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x5fefffbffd7fde7ffffffffffefffffefff7ffefffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 207 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2352
