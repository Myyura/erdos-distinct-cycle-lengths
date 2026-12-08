module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2569
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 283), (271, 272), (273, 274), (271, 272), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (277, 269), (273, 274), (277, 269), (273, 274), (273, 274), (273, 274), (271, 271), (283, 283), (283, 283), (283, 283), (273, 274), (273, 274), (283, 283), (283, 283), (271, 271)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data99.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1096,1098),[256]⟩,
  ⟨(1100,1102),[1, 3, 384]⟩,
  ⟨(1104,1120),[192]⟩,
  ⟨(1112,1114),[6, 60, 96]⟩,
  ⟨(1630,1634),[257]⟩,
  ⟨(1640,1654),[320]⟩,
  ⟨(1646,1650),[5]⟩,
  ⟨(1652,1666),[160]⟩,
  ⟨(1654,1658),[128]⟩,
  ⟨(1658,1662),[2, 58, 92]⟩,
  ⟨(2185,2186),[8, 16]⟩,
  ⟨(2188,2194),[129, 258]⟩,
  ⟨(2188,2200),[288]⟩,
  ⟨(2192,2198),[57]⟩,
  ⟨(2196,2208),[64]⟩,
  ⟨(2200,2212),[156]⟩,
  ⟨(2204,2210),[4, 90]⟩,
  ⟨(2727,2728),[265, 273]⟩,
  ⟨(2732,2742),[65]⟩,
  ⟨(2734,2742),[260]⟩,
  ⟨(2736,2746),[284]⟩,
  ⟨(2738,2746),[89]⟩,
  ⟨(2739,2740),[9, 11, 13, 17, 19, 21, 41, 49, 73, 81, 137, 145, 264, 266, 268, 272, 274, 276, 296, 304, 328, 336, 392, 400]⟩,
  ⟨(2744,2754),[32]⟩,
  ⟨(2746,2754),[130]⟩,
  ⟨(2748,2758),[154]⟩,
  ⟨(2750,2758),[56]⟩,
  ⟨(2751,2752),[10, 12, 14, 18, 20, 22, 40, 42, 44, 48, 50, 52, 72, 74, 76, 80, 82, 84, 104, 112, 136, 138, 140, 144, 146, 148, 168, 176, 200, 208]⟩,
  ⟨(3280,3288),[33]⟩,
  ⟨(3280,3290),[312]⟩,
  ⟨(3284,3292),[153, 282]⟩,
  ⟨(3292,3300),[28, 66]⟩,
  ⟨(3292,3302),[132]⟩,
  ⟨(3293,3294),[267, 269, 271, 275, 277, 279, 297, 299, 301, 305, 307, 309, 329, 331, 333, 337, 339, 341, 361, 369, 393, 395, 397, 401, 403, 405, 425, 433, 457, 465]⟩,
  ⟨(3296,3306),[88]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x2020000020200002b2b0100020200002b2b01012b2b0114bfbf1700000000000101010001010116171717000101011717170717171703107f7f7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3305,3306),[15, 23, 43, 45, 47, 51, 53, 55, 75, 77, 79, 83, 85, 87, 105, 107, 109, 113, 115, 117, 139, 141, 143, 147, 149, 151, 169, 171, 173, 177, 179, 181, 201, 203, 205, 209, 211, 213, 233, 241, 270, 278, 298, 300, 302, 306, 308, 310, 330, 332, 334, 338, 340, 342, 360, 362, 364, 368, 370, 372, 394, 396, 398, 402, 404, 406, 424, 426, 428, 432, 434, 436, 456, 458, 460, 464, 466, 468, 488, 496]⟩,
  ⟨(3317,3318),[46, 54, 78, 86, 106, 108, 110, 114, 116, 118, 142, 150, 170, 172, 174, 178, 180, 182, 202, 204, 206, 210, 212, 214, 232, 234, 236, 240, 242, 244]⟩,
  ⟨(3820,3826),[281]⟩,
  ⟨(3826,3838),[344]⟩,
  ⟨(3828,3834),[29]⟩,
  ⟨(3838,3850),[184]⟩,
  ⟨(3840,3846),[26, 34, 68]⟩,
  ⟨(3844,3850),[152]⟩,
  ⟨(3859,3860),[303, 311, 335, 343, 363, 365, 367, 371, 373, 375, 399, 407, 427, 429, 431, 435, 437, 439, 459, 461, 463, 467, 469, 471, 489, 491, 493, 497, 499, 501]⟩,
  ⟨(3871,3872),[111, 119, 175, 183, 207, 215, 235, 237, 239, 243, 245, 247, 366, 374, 430, 438, 462, 470, 490, 492, 494, 498, 500, 502]⟩,
  ⟨(3883,3884),[238, 246]⟩,
  ⟨(4376,4380),[25, 27, 408]⟩,
  ⟨(4380,4384),[280]⟩,
  ⟨(4384,4398),[216]⟩,
  ⟨(4388,4392),[30, 36, 120]⟩,
  ⟨(4425,4426),[495, 503]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2569
