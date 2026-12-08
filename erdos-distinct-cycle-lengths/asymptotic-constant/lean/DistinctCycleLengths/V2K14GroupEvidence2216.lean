module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2216
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 294), (298, 299), (298, 299), (298, 299), (298, 299), (294, 294), (298, 299), (298, 299), (294, 294), (294, 294), (298, 299), (298, 299), (294, 294), (298, 299), (298, 299), (294, 294), (298, 299), (298, 299), (298, 299), (298, 299), (294, 294), (298, 299), (294, 294), (298, 299)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data4.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1780,1784),[1, 2, 4, 8, 9, 12, 16, 18, 20, 32, 33, 34, 64, 73, 82, 128, 140, 162, 306, 321, 352, 388, 400, 461]⟩,
  ⟨(2368,2372),[13, 15, 27, 46, 50, 58, 256, 264, 320, 384, 448, 450]⟩,
  ⟨(2376,2382),[3, 6, 24, 40, 65, 80, 93, 115, 132, 160, 173, 182, 272, 288, 449, 452]⟩,
  ⟨(2384,2392),[81, 164]⟩,
  ⟨(2964,2970),[11, 14, 19, 22, 25, 26, 28, 29, 35, 38, 41, 42, 44, 45, 51, 54, 66, 68, 70, 72, 77, 96, 104, 114, 129, 130, 131, 136, 141, 144, 152, 178, 257, 260, 274, 275, 284, 290, 294, 297, 322, 328, 329, 333, 354, 367, 370, 379, 386, 392, 396, 397, 402, 415, 434, 446, 457, 460, 464, 470, 473, 480, 483, 492]⟩,
  ⟨(2972,2980),[5, 10, 17, 36, 48, 69, 83, 84, 89, 91, 97, 112, 133, 148, 161, 166, 172, 174, 176, 197, 209, 228, 240, 255, 304, 353, 355, 361, 404, 406, 412, 453]⟩,
  ⟨(3552,3558),[31, 47, 59, 62, 265, 268, 332, 334, 338, 346, 393, 395, 418, 426, 466, 482]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100d024532374004040490553b150804820f0404730700050245100d13138001001000020020004570570111313f000d01032a1f23774c4df75fbf5fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3560,3568),[7, 23, 39, 56, 57, 60, 74, 79, 92, 95, 99, 100, 103, 122, 123, 124, 127, 138, 143, 145, 150, 151, 169, 175, 185, 186, 190, 191, 193, 196, 205, 208, 224, 242, 258, 273, 276, 280, 282, 289, 292, 296, 298, 317, 324, 336, 345, 358, 363, 365, 371, 385, 403, 413, 414, 416, 428, 438, 451, 454, 456, 459, 462, 465, 468, 481, 484, 503]⟩,
  ⟨(3568,3578),[67, 85, 88, 113, 134, 165, 168, 180, 221, 237, 243, 246, 305, 308, 469, 485]⟩,
  ⟨(4148,4156),[55, 61, 63, 78, 102, 106, 108, 111, 126, 139, 147, 153, 154, 159, 187, 194, 200, 202, 259, 261, 262, 263, 267, 269, 270, 283, 285, 286, 287, 299, 301, 302, 303, 326, 330, 335, 342, 344, 347, 348, 349, 366, 374, 378, 383, 387, 394, 399, 411, 419, 424, 425, 429, 430, 435, 442, 447, 472, 474, 475, 478, 488, 490, 491, 494, 496, 498, 499, 502, 504, 507, 510]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100d024532374004040490553b150804820f0404730700050245100d13138001001000020020004570570111313f000d01032a1f23774c4df75fbf5fff7e = some 0x49cd5d3f4f777b7fc44c770df85dbf1f8c4cea4f3f45f7572017ef57fd1f7bff804d201120032536ce55f37787dbbd7fdc0f95dbbb3fe77fffcdf7dfbfdffffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4156,4166),[71, 101, 109, 116, 118, 120, 135, 149, 157, 177, 179, 184, 195, 198, 211, 216, 217, 223, 230, 232, 236, 239, 251, 254, 277, 278, 291, 293, 313, 316, 331, 359, 362, 375, 377, 381, 398, 407, 410, 439, 444, 445, 471, 476, 487, 489, 497, 500]⟩,
  ⟨(4164,4176),[87, 117, 121, 167, 181, 188, 212, 213, 215, 225, 229, 231, 241, 244, 247, 249, 252, 253, 312, 357, 369, 405, 436, 455]⟩,
  ⟨(4736,4744),[350, 427]⟩,
  ⟨(4752,4764),[207, 250, 309, 501]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x49cd5d3f4f777b7fc44c770df85dbf1f8c4cea4f3f45f7572017ef57fd1f7bff804d201120032536ce55f37787dbbd7fdc0f95dbbb3fe77fffcdf7dfbfdffffe = some 0x49ff5fbf5ff77bfff4dc7f0dfcfdff1faeceeeef7f45ff573337ef7ffd7f7bfffedfb1f3a3bba57edf7ff3f7a7fbbdffdf7fb5fbbbbfe7ffffcdf7dfbfdffffe := by decide +kernel
theorem ends2 : part2.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0x49ff5fbf5ff77bfff4dc7f0dfcfdff1faeceeeef7f45ff573337ef7ffd7f7bfffedfb1f3a3bba57edf7ff3f7a7fbbdffdf7fb5fbbbbfe7ffffcdf7dfbfdffffe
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2216
