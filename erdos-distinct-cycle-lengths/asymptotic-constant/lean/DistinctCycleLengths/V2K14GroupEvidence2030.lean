module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2030
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(368, 362), (293, 296), (293, 296), (293, 296), (293, 296), (303, 298), (293, 296), (293, 296), (303, 298), (303, 298), (293, 296), (293, 296), (303, 298), (293, 296), (293, 296), (238, 234), (293, 296), (293, 296), (293, 296), (293, 296), (303, 298), (293, 296), (303, 298), (293, 296)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data4.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1713,1716),[306, 321, 352, 388, 400, 461]⟩,
  ⟨(1778,1780),[9, 12, 18, 20, 33, 34, 64, 73, 82, 128, 140, 162]⟩,
  ⟨(1843,1844),[1, 2, 4, 8, 16, 32]⟩,
  ⟨(2299,2308),[272, 288, 449, 452]⟩,
  ⟨(2312,2319),[264, 450]⟩,
  ⟨(2344,2368),[81, 164]⟩,
  ⟨(2364,2372),[3, 6, 24, 40, 93, 115, 173, 182]⟩,
  ⟨(2376,2384),[15, 27, 46, 58, 256, 320, 384, 448]⟩,
  ⟨(2429,2436),[65, 80, 132, 160]⟩,
  ⟨(2440,2449),[13, 50]⟩,
  ⟨(2885,2900),[355, 361, 406, 412]⟩,
  ⟨(2904,2905),[257, 260, 275, 284, 294, 297, 322, 328, 333, 367, 370, 379, 386, 392, 397, 415, 434, 446, 464, 470, 473, 480, 483, 492]⟩,
  ⟨(2950,2964),[5, 10, 17, 36, 48, 69, 84, 91, 97, 112, 133, 148, 161, 174, 176, 197, 209, 228, 240, 255, 304, 353, 404, 453]⟩,
  ⟨(2968,2970),[29, 45, 51, 54, 70, 104, 131, 152, 274, 290, 329, 354, 396, 402, 457, 460]⟩,
  ⟨(3015,3028),[83, 89, 166, 172]⟩,
  ⟨(3032,3035),[11, 14, 19, 22, 25, 26, 28, 35, 38, 41, 42, 44, 66, 68, 72, 77, 96, 114, 129, 130, 136, 141, 144, 178]⟩,
  ⟨(3471,3492),[305, 308, 469, 485]⟩,
  ⟨(3491,3496),[258, 282, 298, 317, 324, 336, 345, 358, 385, 403, 416, 428, 456, 459, 462, 503]⟩,
  ⟨(3500,3511),[334, 346, 395, 426]⟩,
  ⟨(3536,3556),[67, 88, 134, 168, 221, 237, 243, 246]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x80102902617b3740041401905d39170804824f0601631720170645140d01178049201020020020004571570111317f000d01032b1f237f044d775f3f5fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3556,3560),[23, 39, 57, 60, 74, 79, 100, 103, 122, 124, 127, 138, 143, 145, 151, 185, 186, 191, 273, 276, 280, 289, 292, 296, 363, 365, 371, 413, 414, 438, 451, 454, 465, 468, 481, 484]⟩,
  ⟨(3564,3576),[265, 268, 332, 338, 393, 418, 466, 482]⟩,
  ⟨(3601,3620),[85, 113, 165, 180]⟩,
  ⟨(3621,3624),[7, 56, 92, 95, 99, 123, 150, 169, 175, 190, 193, 196, 205, 208, 224, 242]⟩,
  ⟨(3628,3641),[31, 47, 59, 62]⟩,
  ⟨(4057,4084),[312, 357, 369, 405, 436, 455]⟩,
  ⟨(4077,4088),[277, 278, 291, 293, 331, 362, 375, 381, 398, 410, 439, 445, 476, 489, 497, 500]⟩,
  ⟨(4092,4097),[263, 267, 269, 270, 287, 303, 342, 348, 419, 425, 474, 490, 498, 504, 507, 510]⟩,
  ⟨(4122,4148),[87, 117, 121, 167, 181, 188, 212, 215, 225, 231, 249, 252]⟩,
  ⟨(4142,4152),[109, 118, 157, 179, 195, 198, 216, 232, 313, 316, 359, 377, 407, 444, 471, 487]⟩,
  ⟨(4156,4162),[63, 202, 259, 261, 262, 283, 285, 286, 299, 301, 302, 326, 330, 335, 344, 347, 349, 366, 374, 378, 383, 387, 394, 399, 411, 424, 429, 430, 435, 442, 447, 472, 475, 478, 488, 491, 494, 496, 499, 502]⟩,
  ⟨(4187,4212),[213, 229, 241, 244, 247, 253]⟩,
  ⟨(4207,4216),[71, 101, 116, 120, 135, 149, 177, 184, 211, 217, 223, 230, 236, 239, 251, 254]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x80102902617b3740041401905d39170804824f0601631720170645140d01178049201020020020004571570111317f000d01032b1f237f044d775f3f5fff7e = some 0x49df5fbf5ff77bfff4dc770dfcfdff1faeceeeef3f45ff573317ef7ffd7f7bfffadfb1f3a3bb247ad77ff3f721f3b5ff9f7f21bbbbbfa7ffdf4df7dfbfdffffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4220,4227),[55, 61, 78, 102, 106, 108, 111, 126, 139, 147, 153, 154, 159, 187, 194, 200]⟩,
  ⟨(4728,4744),[207, 250, 309, 501]⟩,
  ⟨(4752,4768),[350, 427]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x49df5fbf5ff77bfff4dc770dfcfdff1faeceeeef3f45ff573317ef7ffd7f7bfffadfb1f3a3bb247ad77ff3f721f3b5ff9f7f21bbbbbfa7ffdf4df7dfbfdffffe = some 0x49ff5fbf5ff77bfff4dc7f0dfcfdff1faeceeeef7f45ff573337ef7ffd7f7bfffedfb1f3a3bba57edf7ff3f7a7fbbdffdf7fb5fbbbbfe7ffffcdf7dfbfdffffe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2030
