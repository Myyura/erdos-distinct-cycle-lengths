module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2602
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(346, 343), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (322, 319), (322, 319), (322, 319), (261, 263), (322, 319), (261, 263), (312, 309), (322, 319), (346, 343)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data83.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1154,1156),[6, 28]⟩,
  ⟨(1164,1166),[112, 192, 384]⟩,
  ⟨(1188,1190),[3, 256]⟩,
  ⟨(1212,1214),[1]⟩,
  ⟨(1678,1680),[108]⟩,
  ⟨(1688,1690),[26, 176, 320]⟩,
  ⟨(1702,1704),[5]⟩,
  ⟨(1712,1714),[2, 128, 257]⟩,
  ⟨(2200,2206),[172]⟩,
  ⟨(2210,2216),[106, 258, 304]⟩,
  ⟨(2224,2230),[4]⟩,
  ⟨(2234,2240),[25, 64, 129]⟩,
  ⟨(2400,2413),[12, 36]⟩,
  ⟨(2410,2423),[10, 16, 34, 56, 72, 96, 136, 160, 264, 288]⟩,
  ⟨(2434,2447),[8, 9, 32, 33]⟩,
  ⟨(2722,2732),[260, 300]⟩,
  ⟨(2732,2742),[130, 170]⟩,
  ⟨(2756,2766),[24, 48, 65, 105]⟩,
  ⟨(3044,3051),[22, 62, 78, 84, 102, 124, 142, 148, 166, 188, 204, 228, 270, 276, 294, 316, 332, 356, 396, 420]⟩,
  ⟨(3054,3061),[82, 122, 146, 186, 202, 208, 226, 248, 274, 314, 330, 336, 354, 376, 394, 400, 418, 440, 456, 480]⟩,
  ⟨(3068,3075),[14, 15, 20, 21, 38, 39, 60, 61, 76, 77, 100, 101, 140, 141, 164, 165, 268, 269, 292, 293]⟩,
  ⟨(3078,3085),[18, 19, 58, 59, 74, 75, 80, 81, 98, 99, 120, 121, 138, 139, 144, 145, 162, 163, 184, 185, 200, 201, 224, 225, 266, 267, 272, 273, 290, 291, 312, 313, 328, 329, 352, 353, 392, 393, 416, 417]⟩,
  ⟨(3092,3099),[13, 37]⟩,
  ⟨(3102,3109),[11, 17, 35, 57, 73, 97, 137, 161, 265, 289]⟩,
  ⟨(3244,3258),[132]⟩,
  ⟨(3254,3268),[66, 280, 298]⟩,
  ⟨(3268,3282),[44]⟩,
  ⟨(3278,3292),[49, 104, 169]⟩,
  ⟨(3688,3689),[214, 254, 342, 382, 406, 446, 462, 468, 486, 508]⟩,
  ⟨(3698,3699),[466, 506]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1400004100144100410000170041170141000017004117011701147f01177f1741000017004117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3712,3713),[86, 87, 126, 127, 150, 151, 190, 191, 206, 207, 212, 213, 230, 231, 252, 253, 278, 279, 318, 319, 334, 335, 340, 341, 358, 359, 380, 381, 398, 399, 404, 405, 422, 423, 444, 445, 460, 461, 484, 485]⟩,
  ⟨(3722,3723),[210, 211, 250, 251, 338, 339, 378, 379, 402, 403, 442, 443, 458, 459, 464, 465, 482, 483, 504, 505]⟩,
  ⟨(3736,3737),[23, 63, 79, 85, 103, 125, 143, 149, 167, 189, 205, 229, 271, 277, 295, 317, 333, 357, 397, 421]⟩,
  ⟨(3746,3747),[83, 123, 147, 187, 203, 209, 227, 249, 275, 315, 331, 337, 355, 377, 395, 401, 419, 441, 457, 481]⟩,
  ⟨(3766,3784),[68]⟩,
  ⟨(3776,3794),[50, 152, 360]⟩,
  ⟨(3790,3808),[45]⟩,
  ⟨(3800,3818),[42, 168, 297]⟩,
  ⟨(4176,4208),[40]⟩,
  ⟨(4288,4310),[46, 52]⟩,
  ⟨(4298,4320),[88, 232, 424]⟩,
  ⟨(4322,4344),[43, 296]⟩,
  ⟨(4346,4368),[41]⟩,
  ⟨(4351,4356),[470, 471, 510, 511]⟩,
  ⟨(4375,4380),[215, 255, 343, 383, 407, 447, 463, 469, 487, 509]⟩,
  ⟨(4385,4390),[467, 507]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2602
