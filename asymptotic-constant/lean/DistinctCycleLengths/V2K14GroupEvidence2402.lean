module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2402
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(264, 265), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298), (297, 298)]
def word : Nat → Nat := fun i => (masks1_30[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1485,1490),[3, 7, 29, 56]⟩,
  ⟨(1749,1755),[0, 1, 14, 105]⟩,
  ⟨(1782,1788),[2, 26, 27, 36, 49, 60, 78, 120, 137, 166, 186, 187]⟩,
  ⟨(2046,2053),[5, 8, 17, 21, 31, 57, 131, 158]⟩,
  ⟨(2079,2086),[19, 22, 133, 159]⟩,
  ⟨(2343,2351),[25, 34, 64, 185]⟩,
  ⟨(2376,2384),[39, 63, 151, 174, 208]⟩,
  ⟨(2640,2649),[4, 9, 30, 43, 58, 70, 108, 112]⟩,
  ⟨(2673,2682),[6, 10, 18, 23, 32, 45, 54, 59, 71, 81, 110, 113, 121, 125, 132, 143, 160, 170, 190, 193]⟩,
  ⟨(2937,2947),[11, 12, 28, 37, 38, 47, 50, 61, 62, 74, 77, 83, 84, 135, 138, 149, 162, 165, 179, 188]⟩,
  ⟨(2970,2980),[15, 16, 48, 79, 94, 96, 97, 106, 107, 117, 118, 136, 154, 167, 177, 205]⟩,
  ⟨(3234,3245),[20, 24, 41, 53, 55, 67, 80, 82, 87, 89, 123, 126, 134, 145, 156, 161, 171, 183, 189, 191, 192, 194, 200, 203]⟩,
  ⟨(3267,3278),[42, 44, 69, 72, 88, 91, 109, 114, 155, 157, 182, 184, 199, 201, 202, 204]⟩,
  ⟨(3531,3543),[33, 52, 65, 76, 95, 104, 116, 140, 152, 153, 164, 175, 176, 196, 206, 207]⟩,
  ⟨(3564,3576),[13, 35, 51, 66, 75, 85, 129, 139, 147, 163, 178, 197]⟩,
  ⟨(3828,3841),[40, 46, 68, 73, 86, 90, 99, 101, 111, 115, 122, 127, 141, 144, 168, 172]⟩,
  ⟨(3861,3874),[100, 102, 124, 128, 142, 146, 169, 173]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1ffb7ffcfffffffaffffbff7fff7bcfffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 209 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4125,4139),[92, 93, 98, 103, 119, 148, 180, 195]⟩,
  ⟨(4158,4172),[130, 150, 181, 198]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1ffb7ffcfffffffaffffbff7fff7bcfffffffffffffffffffffff = some 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 209 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 209 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2402
