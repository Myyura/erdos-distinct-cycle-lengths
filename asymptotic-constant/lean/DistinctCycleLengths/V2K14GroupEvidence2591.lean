module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2591
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(303, 300), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (267, 269), (303, 300), (303, 300), (303, 300), (267, 269), (303, 300), (267, 269), (303, 300), (279, 276), (303, 300)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data84.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1116),[3, 6]⟩,
  ⟨(1138,1140),[1, 28, 112, 192, 256, 384]⟩,
  ⟨(1650,1652),[2, 26]⟩,
  ⟨(1674,1676),[5, 108, 128, 176, 257, 320]⟩,
  ⟨(2184,2190),[106, 258]⟩,
  ⟨(2208,2214),[4, 25, 64, 129, 172, 304]⟩,
  ⟨(2415,2428),[10, 34]⟩,
  ⟨(2439,2452),[8, 9, 12, 16, 32, 33, 36, 56, 72, 96, 136, 160, 264, 288]⟩,
  ⟨(2718,2728),[130, 170]⟩,
  ⟨(2742,2752),[24, 48, 65, 105, 260, 300]⟩,
  ⟨(3021,3028),[11, 14, 15, 18, 19, 22, 35, 38, 39, 58, 59, 62, 74, 75, 78, 82, 98, 99, 102, 122, 138, 139, 142, 146, 162, 163, 166, 186, 202, 226, 266, 267, 270, 274, 290, 291, 294, 314, 330, 354, 394, 418]⟩,
  ⟨(3045,3052),[13, 17, 20, 21, 37, 57, 60, 61, 73, 76, 77, 80, 81, 84, 97, 100, 101, 120, 121, 124, 137, 140, 141, 144, 145, 148, 161, 164, 165, 184, 185, 188, 200, 201, 204, 208, 224, 225, 228, 248, 265, 268, 269, 272, 273, 276, 289, 292, 293, 312, 313, 316, 328, 329, 332, 336, 352, 353, 356, 376, 392, 393, 396, 400, 416, 417, 420, 440, 456, 480]⟩,
  ⟨(3252,3266),[66, 298]⟩,
  ⟨(3276,3290),[44, 49, 104, 132, 169, 280]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100000100010000170001170101000017000117011701147f01177f1701000017000117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3627,3628),[23, 63, 79, 83, 86, 87, 103, 123, 126, 127, 143, 147, 150, 151, 167, 187, 190, 191, 203, 206, 207, 210, 211, 214, 227, 230, 231, 250, 251, 254, 271, 275, 278, 279, 295, 315, 318, 319, 331, 334, 335, 338, 339, 342, 355, 358, 359, 378, 379, 382, 395, 398, 399, 402, 403, 406, 419, 422, 423, 442, 443, 446, 458, 459, 462, 466, 482, 483, 486, 506]⟩,
  ⟨(3651,3652),[85, 125, 149, 189, 205, 209, 212, 213, 229, 249, 252, 253, 277, 317, 333, 337, 340, 341, 357, 377, 380, 381, 397, 401, 404, 405, 421, 441, 444, 445, 457, 460, 461, 464, 465, 468, 481, 484, 485, 504, 505, 508]⟩,
  ⟨(3786,3804),[42, 50]⟩,
  ⟨(3810,3828),[45, 68, 152, 168, 297, 360]⟩,
  ⟨(4228,4233),[215, 255, 343, 383, 407, 447, 463, 467, 470, 471, 487, 507, 510, 511]⟩,
  ⟨(4252,4257),[469, 509]⟩,
  ⟨(4272,4304),[40]⟩,
  ⟨(4320,4342),[43, 46]⟩,
  ⟨(4344,4366),[41, 52, 88, 232, 296, 424]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2591
