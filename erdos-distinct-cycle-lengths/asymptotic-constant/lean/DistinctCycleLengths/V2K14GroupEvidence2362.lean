module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2362
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 270), (269, 270), (269, 270), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (301, 302)]
def word : Nat → Nat := fun i => (masks1_73[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1441,1446),[1, 3, 109]⟩,
  ⟨(1505,1510),[46, 94, 124]⟩,
  ⟨(1742,1748),[0, 7, 56]⟩,
  ⟨(1806,1812),[13, 29, 50, 70, 114, 160]⟩,
  ⟨(2043,2050),[4, 9, 11, 58, 110, 158]⟩,
  ⟨(2107,2114),[2, 12, 19, 51, 60, 66, 73, 88, 116, 139, 147, 159]⟩,
  ⟨(2344,2352),[5, 15, 16, 34, 42, 43, 49, 71, 84, 92, 111, 113]⟩,
  ⟨(2408,2416),[82, 137, 203]⟩,
  ⟨(2645,2654),[30, 36, 47, 52, 53, 72, 74, 86, 123, 132, 152, 172]⟩,
  ⟨(2709,2718),[115, 171]⟩,
  ⟨(2946,2956),[6, 8, 14, 54, 57, 62, 64, 68, 76, 90, 112, 118, 120, 121, 126, 136, 141, 149, 153, 161, 162, 163, 166, 174]⟩,
  ⟨(3010,3020),[23, 40, 48, 63, 91, 93, 97, 107, 119, 125, 130, 142, 154, 168, 176, 181, 187, 198]⟩,
  ⟨(3247,3258),[10, 17, 18, 20, 26, 31, 38, 44, 45, 59, 61, 67, 75, 78, 79, 80, 89, 95, 104, 105, 117, 122, 133, 140, 146, 151, 164, 165, 170, 185, 192, 196, 201]⟩,
  ⟨(3311,3322),[24, 39, 81, 100, 138, 157, 177, 186, 200]⟩,
  ⟨(3548,3560),[22, 28, 32, 35, 55, 69, 77, 83, 85, 98, 103, 134, 143, 155, 167, 169, 173, 175, 189, 197, 202]⟩,
  ⟨(3612,3624),[21, 65, 148, 194]⟩,
  ⟨(3849,3862),[25, 27, 37, 87, 96, 99, 101, 106, 127, 128, 131, 144, 145, 150, 156, 178, 179, 184, 190, 191, 193, 195, 199, 206]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x4fffef2fffffffffff7dffffefbffffffffffffffdfdffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4150,4164),[33, 41, 102, 108, 129, 135, 180, 182, 183, 188, 204, 205]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x4fffef2fffffffffff7dffffefbffffffffffffffdfdffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2362
