module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1860
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 290), (304, 305), (304, 305), (246, 246), (246, 246), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305), (304, 305)]
def word : Nat → Nat := fun i => (masks1_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1447,1451),[3, 109]⟩,
  ⟨(1520,1525),[1, 20, 92, 175]⟩,
  ⟨(1708,1712),[55, 114]⟩,
  ⟨(1751,1756),[7, 29]⟩,
  ⟨(1824,1830),[0, 13, 22, 96, 137]⟩,
  ⟨(2012,2017),[33, 39, 73, 116, 123]⟩,
  ⟨(2055,2061),[4, 9, 31, 110]⟩,
  ⟨(2128,2135),[2, 11, 12, 25, 86, 97, 135, 136, 168]⟩,
  ⟨(2316,2322),[113]⟩,
  ⟨(2359,2366),[5, 15, 16, 60, 68, 69, 82, 111]⟩,
  ⟨(2432,2440),[23, 90, 95, 108, 156, 166]⟩,
  ⟨(2620,2627),[115]⟩,
  ⟨(2663,2671),[26, 56, 62, 84, 100, 128, 161, 194]⟩,
  ⟨(2736,2745),[19, 24, 98, 148, 176]⟩,
  ⟨(2924,2932),[35, 36, 37, 44, 54, 66, 75, 118, 119, 132, 186, 197, 202]⟩,
  ⟨(2967,2976),[6, 8, 28, 30, 41, 101, 112, 120, 121, 126, 130, 139, 140, 143, 178, 195]⟩,
  ⟨(3040,3050),[14, 21, 88, 89, 91, 138, 145, 152, 165, 170, 171, 177, 182]⟩,
  ⟨(3228,3237),[34, 45, 64, 65, 72, 78, 117, 124, 133, 184, 185, 200]⟩,
  ⟨(3271,3281),[10, 17, 18, 32, 40, 50, 51, 57, 70, 71, 80, 93, 99, 103, 104, 122, 129, 141, 142, 149, 162, 191]⟩,
  ⟨(3344,3355),[87, 105, 106, 147, 154, 155, 167, 169]⟩,
  ⟨(3532,3542),[38, 43, 74, 76, 125, 131, 193, 198]⟩,
  ⟨(3575,3586),[27, 42, 49, 58, 61, 81, 83, 102, 144, 151, 163, 172, 188, 196]⟩,
  ⟨(3648,3660),[107, 146, 157]⟩,
  ⟨(3836,3847),[46, 52, 77, 134, 199, 201]⟩,
  ⟨(3879,3891),[47, 63, 79, 85, 94, 127, 150, 160, 173, 174, 179, 180, 189, 190, 192, 206]⟩,
  ⟨(3952,3965),[153, 183]⟩,
  ⟨(4140,4152),[53, 67, 187, 203]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x4fffffdfffef3ffffffffffffffffffffffff7feffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4183,4196),[48, 59, 158, 159, 164, 181, 204, 205]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x4fffffdfffef3ffffffffffffffffffffffff7feffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1860
