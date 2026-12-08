module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis23

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2854
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 315), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (318, 315), (318, 315), (318, 315), (318, 315), (264, 266), (264, 266), (318, 315), (318, 315), (318, 315)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data92.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1162,1164),[1, 6, 60, 65, 96, 130, 256, 384]⟩,
  ⟨(1692,1694),[33, 58, 64, 92, 128, 132, 257, 258]⟩,
  ⟨(2112,2128),[8, 16]⟩,
  ⟨(2220,2226),[2, 29, 32, 90, 129, 184, 260, 320]⟩,
  ⟨(2748,2758),[3, 4, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 27, 28, 40, 41, 42, 44, 48, 49, 50, 52, 72, 73, 74, 76, 80, 81, 82, 84, 104, 112, 136, 137, 138, 140, 144, 145, 146, 148, 168, 176, 192, 200, 208, 216, 264, 265, 266, 268, 272, 273, 274, 276, 288, 296, 304, 312, 328, 336, 392, 400]⟩,
  ⟨(3276,3290),[5, 26, 56, 66, 153, 160, 284, 344]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1010100000000010101010101010110171717000000000101010101010101021717170001010114171707151717033c7f7f7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3384,3388),[15, 23, 43, 45, 46, 47, 51, 53, 54, 55, 75, 77, 78, 79, 83, 85, 86, 87, 105, 106, 107, 108, 109, 110, 113, 114, 115, 116, 117, 118, 139, 141, 142, 143, 147, 149, 150, 151, 169, 170, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 201, 202, 203, 204, 205, 206, 209, 210, 211, 212, 213, 214, 232, 233, 234, 236, 240, 241, 242, 244, 267, 269, 270, 271, 275, 277, 278, 279, 297, 298, 299, 300, 301, 302, 305, 306, 307, 308, 309, 310, 329, 330, 331, 332, 333, 334, 337, 338, 339, 340, 341, 342, 360, 361, 362, 364, 368, 369, 370, 372, 393, 394, 395, 396, 397, 398, 401, 402, 403, 404, 405, 406, 424, 425, 426, 428, 432, 433, 434, 436, 456, 457, 458, 460, 464, 465, 466, 468, 488, 496]⟩,
  ⟨(3804,3822),[34, 57, 68, 88, 152, 156, 281, 282]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1010100000000010101010101010110171717000000000101010101010101021717170001010114171707151717033c7f7f7e = some 0x101000017170000171700007f7f0100171700017f7f01017f7f0116ffff1700171700017f7f01017f7f0113ffff17007f7f0115ffff1717ffff073cffff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4018,4020),[111, 119, 175, 183, 207, 215, 235, 237, 238, 239, 243, 245, 246, 247, 303, 311, 335, 343, 363, 365, 366, 367, 371, 373, 374, 375, 399, 407, 427, 429, 430, 431, 435, 437, 438, 439, 459, 461, 462, 463, 467, 469, 470, 471, 489, 490, 491, 492, 493, 494, 497, 498, 499, 500, 501, 502]⟩,
  ⟨(4332,4354),[25, 30, 36, 89, 120, 154, 280, 408]⟩,
  ⟨(4648,4656),[495, 503]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x101000017170000171700007f7f0100171700017f7f01017f7f0116ffff1700171700017f7f01017f7f0113ffff17007f7f0115ffff1717ffff073cffff7e = some 0xffff0000ffff0000ffff0001ffff0100ffff0001ffff0101ffff0117ffff1700ffff0001ffff0101ffff0117ffff1701ffff0117ffff1717ffff177effff7e := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2854
