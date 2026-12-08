module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1884
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(291, 292), (293, 294), (291, 292), (291, 292), (293, 294), (291, 292), (291, 292), (291, 292), (291, 292), (293, 294), (291, 292), (291, 292), (291, 292), (293, 294), (293, 294), (293, 294), (291, 292), (293, 294), (291, 292), (291, 292), (291, 292)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1459,1464),[3, 51, 57, 115]⟩,
  ⟨(1461,1466),[29, 159]⟩,
  ⟨(1748,1754),[14, 35, 77, 107]⟩,
  ⟨(1750,1756),[1, 7, 26, 30, 158]⟩,
  ⟨(2039,2046),[0, 2, 8, 17, 19, 27]⟩,
  ⟨(2041,2048),[5, 22, 34, 44, 59, 64, 108, 123]⟩,
  ⟨(2043,2050),[31, 37, 157, 180]⟩,
  ⟨(2332,2340),[62, 97, 119, 146]⟩,
  ⟨(2334,2342),[21, 33, 67, 84, 109, 135, 162, 187]⟩,
  ⟨(2336,2344),[54, 165, 181]⟩,
  ⟨(2625,2634),[10, 25, 71, 73, 88, 95, 111, 128]⟩,
  ⟨(2627,2636),[134, 141, 184, 202]⟩,
  ⟨(2629,2638),[182, 183]⟩,
  ⟨(2912,2922),[6, 45, 58, 126]⟩,
  ⟨(2914,2924),[9, 18, 28, 50, 172]⟩,
  ⟨(2916,2926),[4, 11, 16, 23, 41, 43, 52, 53, 60, 65, 75, 82, 114, 116, 132, 133]⟩,
  ⟨(2918,2928),[32, 38, 48, 55, 138, 143, 151, 160, 166, 171, 177]⟩,
  ⟨(2920,2930),[85, 90, 92, 161, 175, 176]⟩,
  ⟨(3205,3216),[12, 15, 36, 46, 76, 83, 110, 125]⟩,
  ⟨(3207,3218),[49, 56, 70, 78, 87, 100, 112, 120, 139, 140, 145, 147, 164, 173]⟩,
  ⟨(3209,3220),[24, 42, 66, 86, 91, 101, 105, 131, 136, 148, 163, 168, 169, 174, 186, 196]⟩,
  ⟨(3211,3222),[39, 178, 189, 206]⟩,
  ⟨(3492,3504),[20]⟩,
  ⟨(3496,3508),[72, 89, 113]⟩,
  ⟨(3498,3510),[13, 47, 81, 124, 149, 195]⟩,
  ⟨(3500,3512),[40, 69, 80, 94, 99, 121, 127, 179, 201]⟩,
  ⟨(3502,3514),[137, 153, 185, 194]⟩,
  ⟨(3504,3516),[188, 205]⟩,
  ⟨(3789,3802),[61, 63, 98, 103, 118, 122]⟩,
  ⟨(3791,3804),[150, 156, 193, 197]⟩,
  ⟨(3793,3806),[68, 79, 93, 104, 117, 130, 198, 200]⟩,
  ⟨(3795,3808),[142, 154, 191, 203]⟩,
  ⟨(3797,3810),[190, 204]⟩,
  ⟨(4082,4096),[74, 96, 129, 144, 152]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f7efffffb7ff7fffffffffffbbfffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4084,4098),[102, 106, 155, 167, 170, 192]⟩,
  ⟨(4086,4100),[199]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7f7efffffb7ff7fffffffffffbbfffffffffffffffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1884
