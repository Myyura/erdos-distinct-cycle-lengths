module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2047
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 273), (300, 305), (300, 305), (300, 305), (300, 305), (281, 273), (300, 305), (292, 297), (281, 273), (281, 273), (300, 305), (292, 297), (281, 273), (292, 297), (292, 297), (281, 273), (292, 297), (292, 297), (292, 297), (292, 297), (281, 273), (300, 305), (281, 273), (300, 305)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data4.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1730,1734),[82, 162, 306, 352, 400]⟩,
  ⟨(1746,1750),[2, 16, 18, 20, 32, 33, 34, 64, 73, 128, 140, 321, 388, 461]⟩,
  ⟨(1762,1766),[1, 4, 8, 9, 12]⟩,
  ⟨(2280,2292),[450]⟩,
  ⟨(2296,2308),[15, 27, 46, 50, 58, 256, 264, 320, 384, 448]⟩,
  ⟨(2312,2324),[13]⟩,
  ⟨(2330,2344),[80, 93, 115, 160, 173, 182, 272, 288]⟩,
  ⟨(2346,2360),[3, 6, 24, 40, 65, 132, 449, 452]⟩,
  ⟨(2368,2408),[81, 164]⟩,
  ⟨(2890,2892),[66, 70, 96, 104, 114, 130, 131, 144, 152, 178, 274, 275, 284, 290, 294, 297, 322, 354, 367, 370, 379, 386, 402, 415, 434, 446, 464, 470, 473, 480, 483, 492]⟩,
  ⟨(2898,2922),[240]⟩,
  ⟨(2906,2908),[11, 14, 19, 22, 25, 26, 28, 29, 35, 38, 41, 42, 44, 45, 51, 54, 68, 72, 77, 129, 136, 141, 257, 260, 328, 329, 333, 392, 396, 397, 457, 460]⟩,
  ⟨(2914,2938),[112, 176, 209, 228, 255, 304]⟩,
  ⟨(2930,2954),[48, 83, 84, 89, 91, 97, 148, 161, 166, 172, 174, 197, 353, 355, 361, 404, 406, 412]⟩,
  ⟨(2946,2970),[10, 17, 36, 69, 133, 453]⟩,
  ⟨(2962,2986),[5]⟩,
  ⟨(3436,3454),[334, 338, 346, 395, 418, 426, 466, 482]⟩,
  ⟨(3452,3470),[31, 47, 59, 62, 265, 268, 332, 393]⟩,
  ⟨(3476,3484),[124, 185, 208, 224, 242, 317]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100d024532374004040490553b150804820f0404730720050245100d13138005001100030020024570570111313f100d01032a1f23774c4df75fbf5fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3492,3500),[56, 57, 60, 74, 79, 92, 95, 99, 100, 103, 122, 123, 127, 138, 143, 145, 150, 151, 169, 175, 186, 190, 191, 193, 196, 205, 258, 273, 276, 280, 282, 289, 292, 296, 298, 336, 345, 358, 363, 365, 371, 403, 413, 414, 416, 428, 438, 451, 454, 459, 462, 465, 468, 481, 484, 503]⟩,
  ⟨(3508,3516),[7, 23, 39, 324, 385, 456]⟩,
  ⟨(3514,3548),[113, 180, 221, 237, 243, 246, 305, 308]⟩,
  ⟨(3530,3564),[67, 85, 88, 134, 165, 168, 469, 485]⟩,
  ⟨(4030,4038),[194, 202, 496, 504]⟩,
  ⟨(4046,4054),[61, 78, 102, 106, 108, 111, 126, 139, 147, 153, 154, 159, 187, 200, 259, 262, 263, 267, 270, 283, 285, 286, 287, 299, 301, 302, 303, 326, 330, 335, 342, 344, 347, 348, 349, 366, 374, 378, 383, 387, 394, 399, 411, 419, 424, 425, 429, 430, 435, 442, 447, 472, 474, 475, 478, 488, 490, 491, 494, 498, 499, 502, 507, 510]⟩,
  ⟨(4062,4070),[55, 63, 261, 269]⟩,
  ⟨(4076,4094),[116, 120, 177, 184, 195, 198, 211, 216, 217, 223, 230, 232, 236, 239, 251, 254, 313, 316, 377, 381, 444, 445, 497, 500]⟩,
  ⟨(4092,4110),[71, 101, 109, 118, 135, 149, 157, 179, 277, 278, 291, 293, 331, 359, 362, 375, 398, 407, 410, 439, 471, 476, 487, 489]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100d024532374004040490553b150804820f0404730720050245100d13138005001100030020024570570111313f100d01032a1f23774c4df75fbf5fff7e = some 0x49df5fbf5ff77b7ff4cc770dfcddff1faecceecf3f45ff573217ef7ffd7f7bffc84db151a30b257ecf5ff377a7fbbdffdd5fb5fbbb3fe7ffffcdf7dfbfdffffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4098,4142),[241, 244, 249, 252, 253]⟩,
  ⟨(4114,4158),[117, 121, 181, 188, 212, 213, 215, 225, 229, 231, 247, 312, 369, 436]⟩,
  ⟨(4130,4174),[87, 167, 357, 405, 455]⟩,
  ⟨(4592,4616),[350, 427]⟩,
  ⟨(4676,4704),[207, 250, 309, 501]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x49df5fbf5ff77b7ff4cc770dfcddff1faecceecf3f45ff573217ef7ffd7f7bffc84db151a30b257ecf5ff377a7fbbdffdd5fb5fbbb3fe7ffffcdf7dfbfdffffe = some 0x49ff5fbf5ff77bfff4dc7f0dfcfdff1faeceeeef7f45ff573337ef7ffd7f7bfffedfb1f3a3bba57edf7ff3f7a7fbbdffdf7fb5fbbbbfe7ffffcdf7dfbfdffffe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2047
