module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2489
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(157, 154), (130, 132), (154, 156), (130, 132), (154, 156), (130, 132), (130, 132), (130, 132), (130, 132), (130, 132), (130, 132), (130, 132), (130, 132), (130, 132), (130, 132), (157, 154), (157, 154), (157, 154), (130, 132), (157, 154), (130, 132), (157, 154), (157, 154), (157, 154)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data86.basis
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1144,1148),[3, 6, 28, 112, 192, 256, 384]⟩,
  ⟨(1240,1244),[1]⟩,
  ⟨(1668,1672),[5, 26, 108, 128, 176, 320]⟩,
  ⟨(1764,1768),[2, 257]⟩,
  ⟨(2188,2200),[25, 64, 106, 172, 304]⟩,
  ⟨(2284,2296),[4, 129, 258]⟩,
  ⟨(2442,2468),[8, 9, 10, 12, 16, 32, 33, 34, 36, 56, 72, 96, 136, 160, 264, 288]⟩,
  ⟨(2708,2728),[48, 105, 170, 300]⟩,
  ⟨(2804,2824),[24, 65, 130, 260]⟩,
  ⟨(3070,3084),[11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 35, 37, 38, 39, 57, 58, 59, 60, 61, 62, 73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 97, 98, 99, 100, 101, 102, 120, 121, 122, 124, 137, 138, 139, 140, 141, 142, 144, 145, 146, 148, 161, 162, 163, 164, 165, 166, 184, 185, 186, 188, 200, 201, 202, 204, 208, 224, 225, 226, 228, 248, 265, 266, 267, 268, 269, 270, 272, 273, 274, 276, 289, 290, 291, 292, 293, 294, 312, 313, 314, 316, 328, 329, 330, 332, 336, 352, 353, 354, 356, 376, 392, 393, 394, 396, 400, 416, 417, 418, 420, 440, 456, 480]⟩,
  ⟨(3228,3256),[44, 169, 298]⟩,
  ⟨(3324,3352),[49, 66, 104, 132, 280]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100000100010000170001170101000017000117011701147f01177f1701000017000117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3698,3700),[23, 63, 79, 83, 85, 86, 87, 103, 123, 125, 126, 127, 143, 147, 149, 150, 151, 167, 187, 189, 190, 191, 203, 205, 206, 207, 209, 210, 211, 212, 213, 214, 227, 229, 230, 231, 249, 250, 251, 252, 253, 254, 271, 275, 277, 278, 279, 295, 315, 317, 318, 319, 331, 333, 334, 335, 337, 338, 339, 340, 341, 342, 355, 357, 358, 359, 377, 378, 379, 380, 381, 382, 395, 397, 398, 399, 401, 402, 403, 404, 405, 406, 419, 421, 422, 423, 441, 442, 443, 444, 445, 446, 457, 458, 459, 460, 461, 462, 464, 465, 466, 468, 481, 482, 483, 484, 485, 486, 504, 505, 506, 508]⟩,
  ⟨(3748,3784),[42, 297]⟩,
  ⟨(3844,3880),[45, 50, 68, 152, 168, 360]⟩,
  ⟨(4256,4320),[40]⟩,
  ⟨(4268,4312),[41]⟩,
  ⟨(4316,4326),[215, 255, 343, 383, 407, 447, 463, 467, 469, 470, 471, 487, 507, 509, 510, 511]⟩,
  ⟨(4364,4408),[43, 46, 52, 88, 232, 296, 424]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2489
