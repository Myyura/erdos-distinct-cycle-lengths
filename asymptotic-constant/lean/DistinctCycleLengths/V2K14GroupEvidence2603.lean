module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2603
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(346, 343), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (322, 319), (322, 319), (322, 319), (261, 263), (322, 319), (261, 263), (322, 319), (322, 319), (346, 343)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data83.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1164,1166),[6, 28, 112, 192, 384]⟩,
  ⟨(1188,1190),[3, 256]⟩,
  ⟨(1212,1214),[1]⟩,
  ⟨(1688,1690),[26, 108, 176, 320]⟩,
  ⟨(1712,1714),[2, 5, 128, 257]⟩,
  ⟨(2210,2216),[106, 172, 258, 304]⟩,
  ⟨(2234,2240),[4, 25, 64, 129]⟩,
  ⟨(2410,2423),[10, 12, 16, 34, 36, 56, 72, 96, 136, 160, 264, 288]⟩,
  ⟨(2434,2447),[8, 9, 32, 33]⟩,
  ⟨(2732,2742),[130, 170, 260, 300]⟩,
  ⟨(2756,2766),[24, 48, 65, 105]⟩,
  ⟨(3054,3061),[22, 62, 78, 82, 84, 102, 122, 124, 142, 146, 148, 166, 186, 188, 202, 204, 208, 226, 228, 248, 270, 274, 276, 294, 314, 316, 330, 332, 336, 354, 356, 376, 394, 396, 400, 418, 420, 440, 456, 480]⟩,
  ⟨(3078,3085),[14, 15, 18, 19, 20, 21, 38, 39, 58, 59, 60, 61, 74, 75, 76, 77, 80, 81, 98, 99, 100, 101, 120, 121, 138, 139, 140, 141, 144, 145, 162, 163, 164, 165, 184, 185, 200, 201, 224, 225, 266, 267, 268, 269, 272, 273, 290, 291, 292, 293, 312, 313, 328, 329, 352, 353, 392, 393, 416, 417]⟩,
  ⟨(3102,3109),[11, 13, 17, 35, 37, 57, 73, 97, 137, 161, 265, 289]⟩,
  ⟨(3254,3268),[66, 132, 280, 298]⟩,
  ⟨(3278,3292),[44, 49, 104, 169]⟩,
  ⟨(3698,3699),[214, 254, 342, 382, 406, 446, 462, 466, 468, 486, 506, 508]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1400004100144100410000170041170141000017004117011701147f01177f1741000017004117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3722,3723),[86, 87, 126, 127, 150, 151, 190, 191, 206, 207, 210, 211, 212, 213, 230, 231, 250, 251, 252, 253, 278, 279, 318, 319, 334, 335, 338, 339, 340, 341, 358, 359, 378, 379, 380, 381, 398, 399, 402, 403, 404, 405, 422, 423, 442, 443, 444, 445, 458, 459, 460, 461, 464, 465, 482, 483, 484, 485, 504, 505]⟩,
  ⟨(3746,3747),[23, 63, 79, 83, 85, 103, 123, 125, 143, 147, 149, 167, 187, 189, 203, 205, 209, 227, 229, 249, 271, 275, 277, 295, 315, 317, 331, 333, 337, 355, 357, 377, 395, 397, 401, 419, 421, 441, 457, 481]⟩,
  ⟨(3776,3794),[50, 68, 152, 360]⟩,
  ⟨(3800,3818),[42, 45, 168, 297]⟩,
  ⟨(4176,4208),[40]⟩,
  ⟨(4298,4320),[46, 52, 88, 232, 424]⟩,
  ⟨(4322,4344),[43, 296]⟩,
  ⟨(4346,4368),[41]⟩,
  ⟨(4361,4366),[470, 471, 510, 511]⟩,
  ⟨(4385,4390),[215, 255, 343, 383, 407, 447, 463, 467, 469, 487, 507, 509]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1400004100144100410000170041170141000017004117011701147f01177f1741000017004117011701167f00177f171701177f00177f077f0310ff177fff7e = some 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2603
