module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2442
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 287), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (276, 278), (290, 287), (290, 287), (290, 287), (276, 278), (300, 297), (276, 278), (290, 287), (290, 287), (290, 287)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data84.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1130,1132),[1, 3, 6, 192, 256, 384]⟩,
  ⟨(1140,1142),[28, 112]⟩,
  ⟨(1684,1686),[2, 5, 108, 128, 257, 320]⟩,
  ⟨(1694,1696),[26, 176]⟩,
  ⟨(2236,2242),[4, 64, 106, 129, 172, 258]⟩,
  ⟨(2246,2252),[25, 304]⟩,
  ⟨(2498,2511),[8, 9, 10, 12, 32, 33, 34, 36, 72, 96, 136, 160, 264, 288]⟩,
  ⟨(2508,2521),[16, 56]⟩,
  ⟨(2788,2798),[65, 105, 130, 170, 260, 300]⟩,
  ⟨(2798,2808),[24, 48]⟩,
  ⟨(3078,3085),[11, 13, 14, 15, 35, 37, 38, 39, 73, 74, 75, 76, 77, 78, 97, 98, 99, 100, 101, 102, 137, 138, 139, 140, 141, 142, 161, 162, 163, 164, 165, 166, 200, 201, 202, 204, 224, 225, 226, 228, 265, 266, 267, 268, 269, 270, 289, 290, 291, 292, 293, 294, 328, 329, 330, 332, 352, 353, 354, 356, 392, 393, 394, 396, 416, 417, 418, 420, 456, 480]⟩,
  ⟨(3088,3095),[17, 18, 19, 20, 21, 22, 57, 58, 59, 60, 61, 62, 80, 81, 82, 84, 120, 121, 122, 124, 144, 145, 146, 148, 184, 185, 186, 188, 208, 248, 272, 273, 274, 276, 312, 313, 314, 316, 336, 376, 400, 440]⟩,
  ⟨(3340,3354),[44, 66, 104, 132, 169, 298]⟩,
  ⟨(3350,3364),[49, 280]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100000100010000170001170101000017000117011701147f01177f1701000017000117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3658,3659),[79, 103, 143, 167, 203, 205, 206, 207, 227, 229, 230, 231, 271, 295, 331, 333, 334, 335, 355, 357, 358, 359, 395, 397, 398, 399, 419, 421, 422, 423, 457, 458, 459, 460, 461, 462, 481, 482, 483, 484, 485, 486]⟩,
  ⟨(3668,3669),[23, 63, 83, 85, 86, 87, 123, 125, 126, 127, 147, 149, 150, 151, 187, 189, 190, 191, 209, 210, 211, 212, 213, 214, 249, 250, 251, 252, 253, 254, 275, 277, 278, 279, 315, 317, 318, 319, 337, 338, 339, 340, 341, 342, 377, 378, 379, 380, 381, 382, 401, 402, 403, 404, 405, 406, 441, 442, 443, 444, 445, 446, 464, 465, 466, 468, 504, 505, 506, 508]⟩,
  ⟨(3892,3910),[42, 45, 68, 168, 297, 360]⟩,
  ⟨(3902,3920),[50, 152]⟩,
  ⟨(4233,4238),[463, 487]⟩,
  ⟨(4243,4248),[215, 255, 343, 383, 407, 447, 467, 469, 470, 471, 507, 509, 510, 511]⟩,
  ⟨(4416,4448),[40]⟩,
  ⟨(4444,4466),[41, 43, 46, 232, 296, 424]⟩,
  ⟨(4454,4476),[52, 88]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100000100010000170001170101000017000117011701147f01177f1701000017000117011701167f00177f171701177f00177f077f0310ff177fff7e = some 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2442
