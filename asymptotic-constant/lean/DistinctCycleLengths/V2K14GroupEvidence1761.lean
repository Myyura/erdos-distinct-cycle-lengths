module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1761
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 292), (291, 292), (316, 316), (291, 292), (316, 316), (291, 292), (316, 316), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292), (291, 292), (316, 316), (291, 292), (316, 316), (316, 316), (316, 316), (291, 292), (291, 292), (291, 292)]
def word : Nat → Nat := fun i => (masks1_57[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1505,1508),[1, 7, 15, 29, 89, 107, 178]⟩,
  ⟨(1796,1800),[0, 3, 10, 26, 95, 113, 135]⟩,
  ⟨(2037,2044),[6, 52]⟩,
  ⟨(2087,2092),[2, 5, 8, 11, 18, 25, 30, 68, 82, 98, 108, 111, 139, 167]⟩,
  ⟨(2378,2384),[16, 31, 36, 54, 59, 60, 66, 70, 80, 81, 115, 123, 160, 164]⟩,
  ⟨(2428,2432),[9, 22, 101, 109, 134, 158, 196]⟩,
  ⟨(2719,2724),[24, 38, 88, 93, 94, 97, 117, 125, 130, 131, 136, 142, 146, 174]⟩,
  ⟨(2960,2968),[4, 13, 14, 17, 21, 34, 35, 71, 85, 92, 110, 114, 173, 177]⟩,
  ⟨(3010,3016),[20, 23, 27, 32, 49, 90, 96, 99, 104, 116, 118, 119, 129, 137, 138, 143, 151, 176, 179, 189, 197]⟩,
  ⟨(3251,3260),[19, 33, 42, 53, 56, 62, 64, 69, 77, 86, 120, 163, 165, 184]⟩,
  ⟨(3301,3308),[12, 28, 37, 47, 50, 61, 72, 74, 75, 83, 102, 105, 112, 121, 127, 140, 141, 149, 150, 155, 162, 168, 170, 183, 186, 195, 198, 202]⟩,
  ⟨(3542,3552),[44, 55, 58, 63, 76, 161, 188]⟩,
  ⟨(3592,3600),[39, 48, 67, 79, 84, 103, 124, 133, 147, 148, 169, 172, 185, 194]⟩,
  ⟨(3642,3648),[100, 132, 144, 154, 157, 193, 204]⟩,
  ⟨(3833,3844),[40, 57, 65, 73, 87, 122, 166]⟩,
  ⟨(3883,3892),[41, 43, 45, 46, 78, 91, 126, 171, 175, 181, 182, 187, 190, 192]⟩,
  ⟨(3933,3940),[106, 128, 145, 156, 159, 199, 200]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x15ff7feffffffcfffffffffffffffffffffffff7ffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4224,4232),[51, 152, 153, 180, 191, 201, 203]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x15ff7feffffffcfffffffffffffffffffffffff7ffffffffffff = some 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends1 : part1.all (groupCheck 205 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1fffffffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 205 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1761
