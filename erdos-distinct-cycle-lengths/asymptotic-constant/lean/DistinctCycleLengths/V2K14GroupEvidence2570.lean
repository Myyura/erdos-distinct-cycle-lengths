module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2570
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 283), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (278, 269), (273, 274), (278, 269), (273, 274), (273, 274), (273, 274), (271, 271), (283, 283), (283, 283), (283, 283), (273, 274), (273, 274), (283, 283), (283, 283), (271, 271)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data99.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1102),[1, 3, 256, 384]⟩,
  ⟨(1104,1122),[192]⟩,
  ⟨(1112,1114),[6, 60, 96]⟩,
  ⟨(1634,1638),[257]⟩,
  ⟨(1640,1656),[320]⟩,
  ⟨(1646,1650),[5]⟩,
  ⟨(1652,1668),[160]⟩,
  ⟨(1658,1662),[2, 58, 92, 128]⟩,
  ⟨(2187,2189),[8, 16]⟩,
  ⟨(2188,2202),[288]⟩,
  ⟨(2192,2198),[57, 129, 258]⟩,
  ⟨(2200,2214),[64, 156]⟩,
  ⟨(2204,2210),[4, 90]⟩,
  ⟨(2729,2731),[265, 273]⟩,
  ⟨(2736,2748),[65, 284]⟩,
  ⟨(2738,2746),[89, 260]⟩,
  ⟨(2741,2743),[9, 11, 13, 17, 19, 21, 41, 49, 73, 81, 137, 145, 264, 266, 268, 272, 274, 276, 296, 304, 328, 336, 392, 400]⟩,
  ⟨(2748,2760),[32, 154]⟩,
  ⟨(2750,2758),[56, 130]⟩,
  ⟨(2753,2755),[10, 12, 14, 18, 20, 22, 40, 42, 44, 48, 50, 52, 72, 74, 76, 80, 82, 84, 104, 112, 136, 138, 140, 144, 146, 148, 168, 176, 200, 208]⟩,
  ⟨(3284,3294),[33, 153, 282, 312]⟩,
  ⟨(3295,3297),[267, 269, 271, 275, 277, 279, 297, 299, 301, 305, 307, 309, 329, 331, 333, 337, 339, 341, 361, 369, 393, 395, 397, 401, 403, 405, 425, 433, 457, 465]⟩,
  ⟨(3296,3306),[28, 66, 88, 132]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x2020000020200002b2b0100020200002b2b01012b2b0114bfbf1700000000000101010001010116171717000101011717170717171703107f7f7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3307,3309),[15, 23, 43, 45, 47, 51, 53, 55, 75, 77, 79, 83, 85, 87, 105, 107, 109, 113, 115, 117, 139, 141, 143, 147, 149, 151, 169, 171, 173, 177, 179, 181, 201, 203, 205, 209, 211, 213, 233, 241, 270, 278, 298, 300, 302, 306, 308, 310, 330, 332, 334, 338, 340, 342, 360, 362, 364, 368, 370, 372, 394, 396, 398, 402, 404, 406, 424, 426, 428, 432, 434, 436, 456, 458, 460, 464, 466, 468, 488, 496]⟩,
  ⟨(3319,3321),[46, 54, 78, 86, 106, 108, 110, 114, 116, 118, 142, 150, 170, 172, 174, 178, 180, 182, 202, 204, 206, 210, 212, 214, 232, 234, 236, 240, 242, 244]⟩,
  ⟨(3820,3828),[281]⟩,
  ⟨(3830,3842),[344]⟩,
  ⟨(3832,3840),[29]⟩,
  ⟨(3842,3854),[184]⟩,
  ⟨(3844,3852),[26, 34, 68, 152]⟩,
  ⟨(3861,3863),[303, 311, 335, 343, 363, 365, 367, 371, 373, 375, 399, 407, 427, 429, 431, 435, 437, 439, 459, 461, 463, 467, 469, 471, 489, 491, 493, 497, 499, 501]⟩,
  ⟨(3873,3875),[111, 119, 175, 183, 207, 215, 235, 237, 239, 243, 245, 247, 366, 374, 430, 438, 462, 470, 490, 492, 494, 498, 500, 502]⟩,
  ⟨(3885,3887),[238, 246]⟩,
  ⟨(4380,4386),[25, 27, 280, 408]⟩,
  ⟨(4388,4402),[216]⟩,
  ⟨(4392,4398),[30, 36, 120]⟩,
  ⟨(4427,4429),[495, 503]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x2020000020200002b2b0100020200002b2b01012b2b0114bfbf1700000000000101010001010116171717000101011717170717171703107f7f7e = some 0xffff0000ffff0000ffff0001ffff0100ffff0001ffff0101ffff0117ffff1700ffff0001ffff0101ffff0117ffff1701ffff0117ffff1717ffff177effff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xffff0000ffff0000ffff0001ffff0100ffff0001ffff0101ffff0117ffff1700ffff0001ffff0101ffff0117ffff1701ffff0117ffff1717ffff177effff7e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2570
