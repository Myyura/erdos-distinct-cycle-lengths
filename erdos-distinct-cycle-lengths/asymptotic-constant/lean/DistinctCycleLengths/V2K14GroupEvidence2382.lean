module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis24

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2382
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 283), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (273, 274), (283, 283), (283, 283), (283, 283), (283, 283), (273, 274), (273, 274), (283, 283), (283, 283), (283, 283)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data99.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1114),[1, 3, 6, 60, 96, 192, 256, 384]⟩,
  ⟨(1658,1662),[2, 5, 58, 92, 128, 160, 257, 320]⟩,
  ⟨(2184,2192),[8, 16]⟩,
  ⟨(2204,2210),[4, 57, 64, 90, 129, 156, 258, 288]⟩,
  ⟨(2750,2758),[9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 32, 40, 41, 42, 44, 48, 49, 50, 52, 56, 65, 72, 73, 74, 76, 80, 81, 82, 84, 89, 104, 112, 130, 136, 137, 138, 140, 144, 145, 146, 148, 154, 168, 176, 200, 208, 260, 264, 265, 266, 268, 272, 273, 274, 276, 284, 296, 304, 328, 336, 392, 400]⟩,
  ⟨(3296,3306),[28, 33, 66, 88, 132, 153, 282, 312]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x101010000000000010101010101011417171700000000000101010001010116171717000101011717170717171703107f7f7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3316,3324),[15, 23, 43, 45, 46, 47, 51, 53, 54, 55, 75, 77, 78, 79, 83, 85, 86, 87, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 139, 141, 142, 143, 147, 149, 150, 151, 169, 170, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 201, 202, 203, 204, 205, 206, 209, 210, 211, 212, 213, 214, 232, 233, 234, 236, 240, 241, 242, 244, 267, 269, 270, 271, 275, 277, 278, 279, 297, 298, 299, 300, 301, 302, 305, 306, 307, 308, 309, 310, 329, 330, 331, 332, 333, 334, 337, 338, 339, 340, 341, 342, 360, 361, 362, 364, 368, 369, 370, 372, 393, 394, 395, 396, 397, 398, 401, 402, 403, 404, 405, 406, 424, 425, 426, 428, 432, 433, 434, 436, 456, 457, 458, 460, 464, 465, 466, 468, 488, 496]⟩,
  ⟨(3842,3854),[26, 29, 34, 68, 152, 184, 281, 344]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x101010000000000010101010101011417171700000000000101010001010116171717000101011717170717171703107f7f7e = some 0x101000017170000171700007f7f0100171700017f7f01017f7f0116ffff1700171700007f7f01017f7f0117ffff17007f7f0117ffff1717ffff0734ffff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(3882,3890),[111, 119, 175, 183, 207, 215, 235, 237, 238, 239, 243, 245, 246, 247, 303, 311, 335, 343, 363, 365, 366, 367, 371, 373, 374, 375, 399, 407, 427, 429, 430, 431, 435, 437, 438, 439, 459, 461, 462, 463, 467, 469, 470, 471, 489, 490, 491, 492, 493, 494, 497, 498, 499, 500, 501, 502]⟩,
  ⟨(4388,4402),[25, 27, 30, 36, 120, 216, 280, 408]⟩,
  ⟨(4448,4456),[495, 503]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x101000017170000171700007f7f0100171700017f7f01017f7f0116ffff1700171700007f7f01017f7f0117ffff17007f7f0117ffff1717ffff0734ffff7e = some 0xffff0000ffff0000ffff0001ffff0100ffff0001ffff0101ffff0117ffff1700ffff0001ffff0101ffff0117ffff1701ffff0117ffff1717ffff177effff7e := by decide +kernel
theorem ends2 : part2.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0xffff0000ffff0000ffff0001ffff0100ffff0001ffff0101ffff0117ffff1700ffff0001ffff0101ffff0117ffff1701ffff0117ffff1717ffff177effff7e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark2
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1,ends2]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1,strict2]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2382
