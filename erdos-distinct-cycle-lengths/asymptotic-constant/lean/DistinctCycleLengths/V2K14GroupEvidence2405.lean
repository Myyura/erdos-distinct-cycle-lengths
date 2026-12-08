module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2405
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(321, 323), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298)]
def word : Nat → Nat := fun i => (masks1_58[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1485,1490),[12, 24, 81, 135]⟩,
  ⟨(1509,1515),[1, 107]⟩,
  ⟨(1782,1788),[0, 5, 14, 57, 104, 112, 172]⟩,
  ⟨(1806,1813),[7, 29]⟩,
  ⟨(2079,2086),[9, 11, 25, 31, 33, 74, 86, 93, 94, 114, 134, 182]⟩,
  ⟨(2103,2111),[3, 4, 16, 55, 67, 108]⟩,
  ⟨(2376,2384),[6, 15, 21, 102, 109, 110, 124, 143, 157, 158, 164]⟩,
  ⟨(2400,2409),[22, 30, 83, 119]⟩,
  ⟨(2673,2682),[10, 26, 82, 133, 140, 146, 166, 186]⟩,
  ⟨(2697,2707),[2, 41, 100, 113, 122, 159]⟩,
  ⟨(2970,2980),[20, 37, 38, 49, 53, 58, 69, 72, 89, 90, 91, 105, 111, 142, 144, 154, 173, 203]⟩,
  ⟨(2994,3005),[8, 13, 27, 28, 35, 43, 64, 75, 77, 78, 84, 85, 95, 96, 116, 118, 131, 136, 137, 138, 177, 184, 195, 196]⟩,
  ⟨(3267,3278),[32, 34, 45, 46, 62, 79, 87, 98, 99, 115, 120, 121, 129, 130, 139, 150, 168, 169, 179, 180, 181, 185, 197, 199]⟩,
  ⟨(3291,3303),[17, 18, 19, 39, 51, 56, 60, 61, 68, 92, 101, 123, 128, 141, 160, 162, 175, 205]⟩,
  ⟨(3564,3576),[42, 59, 70, 71, 103, 125, 126, 153, 163, 176, 193, 202, 206]⟩,
  ⟨(3588,3601),[23, 36, 44, 48, 66, 97, 117, 147, 165, 171, 178, 188]⟩,
  ⟨(3861,3874),[47, 63, 80, 132, 151, 167, 187, 198]⟩,
  ⟨(3885,3899),[40, 52, 73, 88, 106, 127, 145, 152, 155, 156, 161, 174, 190, 191, 192, 204]⟩,
  ⟨(4158,4172),[50, 54, 189, 194]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7cffff7ffbffffcfffffffffffffffffeffdffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4182,4197),[65, 76, 148, 149, 170, 183, 200, 201]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7cffff7ffbffffcfffffffffffffffffeffdffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2405
