module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2353
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 295), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (294, 295), (298, 299), (294, 295), (294, 295), (298, 299), (294, 295), (298, 299), (298, 299), (298, 299), (294, 295), (298, 299), (298, 299), (298, 299), (298, 299), (294, 295), (298, 299), (294, 295), (298, 299)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data6.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1486,1491),[2, 8]⟩,
  ⟨(1780,1786),[1, 4, 16, 20, 32, 33, 73, 82, 140, 162, 269, 324, 336, 385, 416, 498]⟩,
  ⟨(2074,2081),[9, 12, 13, 18, 34, 50, 64, 128, 256, 448]⟩,
  ⟨(2082,2089),[65, 80, 132, 160]⟩,
  ⟨(2368,2376),[15, 27, 46, 58, 258, 320, 384, 456]⟩,
  ⟨(2376,2384),[93, 115, 173, 182]⟩,
  ⟨(2670,2679),[3, 6, 19, 22, 24, 25, 28, 35, 38, 40, 41, 44, 68, 96, 129, 144, 257, 260, 332, 338, 393, 418, 464, 480]⟩,
  ⟨(2678,2687),[81, 164, 261, 496]⟩,
  ⟨(2964,2974),[11, 14, 26, 42, 66, 70, 72, 77, 104, 114, 130, 131, 136, 141, 152, 178, 265, 268, 278, 281, 291, 300, 351, 382, 431, 443, 466, 467, 476, 482, 486, 489]⟩,
  ⟨(2972,2982),[5, 17, 36, 48, 83, 89, 166, 172, 197, 209, 228, 240, 255, 340, 417]⟩,
  ⟨(3258,3269),[29, 45, 51, 54, 272, 288, 322, 328, 329, 333, 354, 370, 386, 392, 396, 397, 402, 434, 449, 452]⟩,
  ⟨(3266,3277),[7, 56, 69, 84, 91, 95, 97, 112, 123, 133, 148, 161, 174, 175, 176, 190, 205, 242, 273, 276, 289, 292, 342, 348, 349, 374, 419, 425, 429, 435, 465, 468, 481, 484]⟩,
  ⟨(3274,3285),[85, 113, 165, 180]⟩,
  ⟨(3552,3564),[31, 47, 59, 62, 274, 290, 331, 362, 398, 410, 457, 460]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x50257101f1313080ca20f0404730740440404b0553b150000101f0257323780050010000220204055f0770111313f080f0103aa3f23774d4df75fbf5ffbfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3560,3572),[30, 43, 76, 92, 98, 99, 103, 124, 137, 146, 150, 151, 169, 185, 192, 193, 196, 208, 224, 259, 262, 311, 321, 350, 352, 388, 400, 427, 472, 488, 509]⟩,
  ⟨(3854,3867),[23, 39, 55, 57, 60, 61, 74, 78, 79, 100, 106, 111, 122, 126, 127, 138, 139, 143, 145, 154, 159, 186, 187, 191, 194, 200, 267, 270, 283, 286, 299, 302, 304, 323, 339, 360, 364, 365, 371, 390, 408, 409, 413, 422, 438, 453, 474, 475, 478, 490, 491, 494]⟩,
  ⟨(3862,3875),[101, 116, 149, 177, 211, 217, 221, 230, 236, 237, 243, 246, 277, 293, 343, 380, 423, 441, 497, 500]⟩,
  ⟨(3870,3883),[247, 253]⟩,
  ⟨(4148,4162),[102, 108, 147, 153, 202, 280, 296, 307, 310, 312, 330, 335, 347, 366, 378, 383, 394, 399, 411, 430, 442, 447, 451, 454, 455, 477, 493]⟩,
  ⟨(4156,4170),[71, 109, 118, 120, 135, 157, 179, 184, 223, 239, 251, 254, 275, 279, 284, 294, 295, 297, 470, 473, 483, 492, 505, 508]⟩,
  ⟨(4164,4178),[87, 121, 167, 188, 213, 229, 241, 244, 341, 372, 421, 433]⟩,
  ⟨(4442,4457),[282, 298, 315, 318, 355, 361, 406, 412, 459, 462, 479, 495]⟩,
  ⟨(4450,4465),[195, 198, 216, 232, 305, 308, 375, 381, 439, 445, 469, 485]⟩,
  ⟨(4458,4473),[117, 181, 215, 231, 249, 252, 309, 501]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x50257101f1313080ca20f0404730740440404b0553b150000101f0257323780050010000220204055f0770111313f080f0103aa3f23774d4df75fbf5ffbfe = some 0x3237ff7fff7f5bfbaeceeaef3f45f757f4dc770df8fdbf1f49fb5fff5fff7a7ffadfb1f1a3ab257fdf7ff2f7a7ffbfbfdf7fb5ffbabff7f77fcdffdfffdffbfe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4736,4752),[363, 414]⟩,
  ⟨(4744,4760),[367, 379, 415, 446]⟩,
  ⟨(4752,4768),[219, 238]⟩,
  ⟨(4768,4784),[245]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x3237ff7fff7f5bfbaeceeaef3f45f757f4dc770df8fdbf1f49fb5fff5fff7a7ffadfb1f1a3ab257fdf7ff2f7a7ffbfbfdf7fb5ffbabff7f77fcdffdfffdffbfe = some 0x3237ff7fff7f5bfbeeceeaefff45f757fcdcff0df8fdbf1f49fb5fff5fff7a7ffafff1f1abab257fdf7ff2f7a7ffbfbfdf7fb5ffbabff7f77fcdffdfffdffbfe := by decide +kernel
theorem ends2 : part2.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0x3237ff7fff7f5bfbeeceeaefff45f757fcdcff0df8fdbf1f49fb5fff5fff7a7ffafff1f1abab257fdf7ff2f7a7ffbfbfdf7fb5ffbabff7f77fcdffdfffdffbfe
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2353
