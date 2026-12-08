module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1886
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 300), (301, 302), (299, 300), (299, 300), (301, 302), (299, 300), (299, 300), (299, 300), (299, 300), (301, 302), (299, 300), (299, 300), (299, 300), (301, 302), (301, 302), (301, 302), (299, 300), (301, 302), (299, 300), (299, 300), (299, 300)]
def word : Nat → Nat := fun i => (masks1_39[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1499,1504),[3, 51, 57, 115]⟩,
  ⟨(1501,1506),[29, 159]⟩,
  ⟨(1796,1802),[14, 35, 77, 107]⟩,
  ⟨(1798,1804),[1, 7, 26, 30, 158]⟩,
  ⟨(2095,2102),[0, 2, 8, 17, 19, 27]⟩,
  ⟨(2097,2104),[5, 22, 34, 44, 59, 64, 108, 123]⟩,
  ⟨(2099,2106),[31, 37, 157, 180]⟩,
  ⟨(2396,2404),[62, 97, 119, 146]⟩,
  ⟨(2398,2406),[21, 33, 67, 84, 109, 135, 162, 187]⟩,
  ⟨(2400,2408),[54, 165, 181]⟩,
  ⟨(2697,2706),[10, 25, 71, 73, 88, 95, 111, 128]⟩,
  ⟨(2699,2708),[134, 141, 184, 202]⟩,
  ⟨(2701,2710),[182, 183]⟩,
  ⟨(2992,3002),[6, 45, 58, 126]⟩,
  ⟨(2994,3004),[9, 18, 28, 50, 172]⟩,
  ⟨(2996,3006),[4, 11, 16, 23, 41, 43, 52, 53, 60, 65, 75, 82, 114, 116, 132, 133]⟩,
  ⟨(2998,3008),[32, 38, 48, 55, 138, 143, 151, 160, 166, 171, 177]⟩,
  ⟨(3000,3010),[85, 90, 92, 161, 175, 176]⟩,
  ⟨(3293,3304),[12, 15, 36, 46, 76, 83, 110, 125]⟩,
  ⟨(3295,3306),[49, 56, 70, 78, 87, 100, 112, 120, 139, 140, 145, 147, 164, 173]⟩,
  ⟨(3297,3308),[24, 42, 66, 86, 91, 101, 105, 131, 136, 148, 163, 168, 169, 174, 186, 196]⟩,
  ⟨(3299,3310),[39, 178, 189, 206]⟩,
  ⟨(3588,3600),[20]⟩,
  ⟨(3592,3604),[72, 89, 113]⟩,
  ⟨(3594,3606),[13, 47, 81, 124, 149, 195]⟩,
  ⟨(3596,3608),[40, 69, 80, 94, 99, 121, 127, 179, 201]⟩,
  ⟨(3598,3610),[137, 153, 185, 194]⟩,
  ⟨(3600,3612),[188, 205]⟩,
  ⟨(3893,3906),[61, 63, 98, 103, 118, 122]⟩,
  ⟨(3895,3908),[150, 156, 193, 197]⟩,
  ⟨(3897,3910),[68, 79, 93, 104, 117, 130, 198, 200]⟩,
  ⟨(3899,3912),[142, 154, 191, 203]⟩,
  ⟨(3901,3914),[190, 204]⟩,
  ⟨(4194,4208),[74, 96, 129, 144, 152]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f7efffffb7ff7fffffffffffbbfffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4196,4210),[102, 106, 155, 167, 170, 192]⟩,
  ⟨(4198,4212),[199]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1886
