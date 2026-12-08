module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_08

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2203
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(228, 224), (323, 298), (323, 298), (274, 291), (274, 291), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295), (299, 295)]
def word : Nat → Nat := fun i => (masks1_71[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1403,1423),[3, 109]⟩,
  ⟨(1475,1495),[20, 92, 175]⟩,
  ⟨(1481,1543),[1]⟩,
  ⟨(1698,1722),[7, 29]⟩,
  ⟨(1744,1762),[55, 114]⟩,
  ⟨(1770,1794),[13, 22, 96, 137]⟩,
  ⟨(1776,1842),[0]⟩,
  ⟨(1993,2021),[4, 9, 31, 110]⟩,
  ⟨(2043,2057),[33, 39, 73, 116, 123]⟩,
  ⟨(2065,2093),[2, 12, 25, 86, 97, 136, 168]⟩,
  ⟨(2071,2141),[11, 135]⟩,
  ⟨(2288,2320),[5, 15, 16, 60, 68, 69, 82, 111]⟩,
  ⟨(2358,2390),[113]⟩,
  ⟨(2360,2392),[108, 156, 166]⟩,
  ⟨(2366,2440),[23, 90, 95]⟩,
  ⟨(2583,2619),[26, 56, 62, 84, 100, 128, 161, 194]⟩,
  ⟨(2641,2647),[115]⟩,
  ⟨(2655,2691),[148]⟩,
  ⟨(2661,2739),[19, 24, 98, 176]⟩,
  ⟨(2878,2918),[6, 8, 28, 30, 41, 101, 112, 120, 121, 126, 130, 139, 140, 143, 178, 195]⟩,
  ⟨(2940,2942),[36, 44, 54, 66, 75, 119, 132, 186, 197, 202]⟩,
  ⟨(2948,2988),[35, 37, 118]⟩,
  ⟨(2950,2990),[21, 89, 91, 145, 152, 171, 177, 182]⟩,
  ⟨(2956,3038),[14, 88, 138, 165, 170]⟩,
  ⟨(3173,3217),[10, 17, 18, 32, 40, 50, 51, 57, 70, 71, 80, 93, 99, 103, 104, 122, 129, 141, 142, 149, 162, 191]⟩,
  ⟨(3237,3239),[45, 65, 78, 133, 185, 200]⟩,
  ⟨(3243,3287),[34, 64, 72, 117, 124, 184]⟩,
  ⟨(3245,3289),[105, 155, 167]⟩,
  ⟨(3251,3337),[87, 106, 147, 154, 169]⟩,
  ⟨(3468,3516),[27, 42, 49, 58, 61, 81, 83, 102, 144, 151, 163, 172, 188, 196]⟩,
  ⟨(3532,3538),[38, 74, 125, 193]⟩,
  ⟨(3538,3586),[43, 76, 131, 198]⟩,
  ⟨(3546,3636),[107, 146, 157]⟩,
  ⟨(3763,3815),[47, 63, 79, 85, 94, 127, 150, 160, 173, 174, 179, 180, 189, 190, 192, 206]⟩,
  ⟨(3833,3885),[46, 52, 77, 134, 199, 201]⟩,
  ⟨(3841,3935),[153, 183]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x47fff7dfffef3ffffffffffffffffffffff7f7deffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 207 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(4058,4114),[48, 59, 158, 159, 164, 181, 204, 205]⟩,
  ⟨(4128,4184),[53, 67, 187, 203]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x47fff7dfffef3ffffffffffffffffffffff7f7deffffffffffff = some 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2203
