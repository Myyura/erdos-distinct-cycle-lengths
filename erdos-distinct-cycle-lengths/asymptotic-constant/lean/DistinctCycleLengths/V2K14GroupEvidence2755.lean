module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis23

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2755
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(142, 141), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (136, 138), (142, 141), (142, 141), (142, 141), (142, 141), (136, 138), (142, 141), (136, 138), (142, 141), (142, 141)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data94.basis
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1116),[1, 3, 10, 60, 96, 192, 256, 384]⟩,
  ⟨(1656,1668),[2, 9, 54, 92, 128, 160, 257, 320]⟩,
  ⟨(2176,2208),[4, 16]⟩,
  ⟨(2200,2220),[8, 53, 64, 86, 129, 156, 258, 288]⟩,
  ⟨(2744,2772),[5, 6, 7, 12, 13, 14, 17, 18, 19, 24, 25, 26, 32, 36, 37, 38, 44, 48, 49, 50, 52, 56, 65, 68, 69, 70, 76, 80, 81, 82, 85, 88, 100, 112, 130, 132, 133, 134, 140, 144, 145, 146, 150, 152, 164, 176, 196, 208, 260, 261, 262, 264, 268, 272, 273, 274, 280, 284, 292, 304, 324, 336, 388, 400]⟩,
  ⟨(3288,3324),[28, 33, 66, 84, 136, 149, 278, 308]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100110000000000010011001100111147117700000000000100110001001111671177000100111177107711771073170f77fe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3312,3336),[15, 27, 39, 45, 46, 47, 51, 57, 58, 59, 71, 77, 78, 79, 83, 89, 90, 91, 101, 102, 103, 108, 109, 110, 113, 114, 115, 120, 121, 122, 135, 141, 142, 143, 147, 153, 154, 155, 165, 166, 167, 172, 173, 174, 177, 178, 179, 184, 185, 186, 197, 198, 199, 204, 205, 206, 209, 210, 211, 216, 217, 218, 228, 229, 230, 236, 240, 241, 242, 248, 263, 269, 270, 271, 275, 281, 282, 283, 293, 294, 295, 300, 301, 302, 305, 306, 307, 312, 313, 314, 325, 326, 327, 332, 333, 334, 337, 338, 339, 344, 345, 346, 356, 357, 358, 364, 368, 369, 370, 376, 389, 390, 391, 396, 397, 398, 401, 402, 403, 408, 409, 410, 420, 421, 422, 428, 432, 433, 434, 440, 452, 453, 454, 460, 464, 465, 466, 472, 484, 496]⟩,
  ⟨(3832,3876),[22, 29, 34, 72, 148, 180, 277, 340]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100110000000000010011001100111147117700000000000100110001001111671177000100111177107711771073170f77fe = some 0x100100107107001071070070f70f101071070071f70f1071f70f11f6ff1f701071070070f70f1071f70f11f7ff1f7070f70f11f7ff1f71f7ff0f73f4ff7fe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(3880,3900),[111, 123, 175, 187, 207, 219, 231, 237, 238, 239, 243, 249, 250, 251, 303, 315, 335, 347, 359, 365, 366, 367, 371, 377, 378, 379, 399, 411, 423, 429, 430, 431, 435, 441, 442, 443, 455, 461, 462, 463, 467, 473, 474, 475, 485, 486, 487, 492, 493, 494, 497, 498, 499, 504, 505, 506]⟩,
  ⟨(4376,4428),[21, 23, 30, 40, 116, 212, 276, 404]⟩,
  ⟨(4448,4464),[495, 507]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x100100107107001071070070f70f101071070071f70f1071f70f11f6ff1f701071070070f70f1071f70f11f7ff1f7070f70f11f7ff1f71f7ff0f73f4ff7fe = some 0xf0ff0f00f0ff0f00f0ff0f00f1ff0f10f0ff0f00f1ff0f10f1ff0f11f7ff1f70f0ff0f00f1ff0f10f1ff0f11f7ff1f70f1ff0f11f7ff1f71f7ff1f77feff7fe := by decide +kernel
theorem ends2 : part2.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0xf0ff0f00f0ff0f00f0ff0f00f1ff0f10f0ff0f00f1ff0f10f1ff0f11f7ff1f70f0ff0f00f1ff0f10f1ff0f11f7ff1f70f1ff0f11f7ff1f71f7ff1f77feff7fe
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2755
