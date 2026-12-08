module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2495
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 308), (264, 266), (278, 280), (264, 266), (254, 256), (264, 266), (288, 290), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (264, 266), (311, 308), (311, 308), (311, 308), (264, 266), (311, 308), (264, 266), (311, 308), (311, 308), (311, 308)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data79.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1148,1150),[6, 28, 112, 192, 256, 384]⟩,
  ⟨(1152,1154),[1]⟩,
  ⟨(1172,1174),[3]⟩,
  ⟨(1678,1680),[26, 108, 128, 176, 320]⟩,
  ⟨(1682,1684),[257]⟩,
  ⟨(1702,1704),[5]⟩,
  ⟨(1706,1708),[2]⟩,
  ⟨(2206,2212),[64, 106, 172, 304]⟩,
  ⟨(2210,2216),[129]⟩,
  ⟨(2230,2236),[25]⟩,
  ⟨(2234,2240),[4, 258]⟩,
  ⟨(2413,2426),[8, 34, 36, 56, 72, 136, 264]⟩,
  ⟨(2437,2450),[9, 33]⟩,
  ⟨(2461,2474),[10, 12, 16, 32, 96, 160, 288]⟩,
  ⟨(2734,2744),[48, 170, 300]⟩,
  ⟨(2738,2748),[65]⟩,
  ⟨(2758,2768),[105]⟩,
  ⟨(2762,2772),[24, 130, 260]⟩,
  ⟨(3035,3042),[14, 18, 20, 62, 78, 82, 84, 98, 100, 120, 142, 146, 148, 162, 164, 184, 200, 226, 228, 248, 270, 274, 276, 290, 292, 312, 328, 354, 356, 376, 392, 418, 420, 440, 456]⟩,
  ⟨(3059,3066),[11, 13, 15, 17, 19, 21, 35, 37, 39, 57, 59, 61, 73, 75, 77, 81, 97, 99, 101, 121, 137, 139, 141, 145, 161, 163, 165, 185, 201, 225, 265, 267, 269, 273, 289, 291, 293, 313, 329, 353, 393, 417]⟩,
  ⟨(3083,3090),[22, 38, 58, 60, 74, 76, 80, 102, 122, 124, 138, 140, 144, 166, 186, 188, 202, 204, 208, 224, 266, 268, 272, 294, 314, 316, 330, 332, 336, 352, 394, 396, 400, 416, 480]⟩,
  ⟨(3262,3276),[44, 298]⟩,
  ⟨(3266,3280),[49]⟩,
  ⟨(3286,3300),[169]⟩,
  ⟨(3290,3304),[66, 104, 132, 280]⟩,
  ⟨(3657,3658),[126, 190, 206, 210, 212, 254, 318, 334, 338, 340, 382, 398, 402, 404, 446, 462, 466, 468, 482, 484, 504]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100001500144100410000170015570141000017001557015701147f01177f1741000017001557015701167f00177f175701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3681,3682),[23, 63, 79, 83, 85, 87, 103, 123, 125, 127, 143, 147, 149, 151, 167, 187, 189, 191, 203, 205, 207, 209, 211, 213, 227, 229, 231, 249, 251, 253, 271, 275, 277, 279, 295, 315, 317, 319, 331, 333, 335, 337, 339, 341, 355, 357, 359, 377, 379, 381, 395, 397, 399, 401, 403, 405, 419, 421, 423, 441, 443, 445, 457, 459, 461, 465, 481, 483, 485, 505]⟩,
  ⟨(3705,3706),[86, 150, 214, 230, 250, 252, 278, 342, 358, 378, 380, 406, 422, 442, 444, 458, 460, 464, 486, 506, 508]⟩,
  ⟨(3790,3808),[42]⟩,
  ⟨(3794,3812),[45]⟩,
  ⟨(3814,3832),[297]⟩,
  ⟨(3818,3836),[50, 68, 152, 168, 360]⟩,
  ⟨(4252,4284),[40]⟩,
  ⟨(4274,4279),[510]⟩,
  ⟨(4298,4303),[215, 255, 343, 383, 407, 447, 463, 467, 469, 471, 487, 507, 509, 511]⟩,
  ⟨(4322,4327),[470]⟩,
  ⟨(4322,4344),[43]⟩,
  ⟨(4342,4364),[41]⟩,
  ⟨(4346,4368),[46, 52, 88, 232, 296, 424]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100001500144100410000170015570141000017001557015701147f01177f1741000017001557015701167f00177f175701177f00177f077f0310ff177fff7e = some 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2495
