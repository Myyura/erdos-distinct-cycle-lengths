module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2488
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(314, 308), (260, 264), (308, 312), (260, 264), (308, 312), (260, 264), (260, 263), (260, 264), (260, 263), (259, 263), (260, 264), (260, 264), (260, 264), (272, 276), (260, 264), (314, 308), (314, 308), (315, 307), (272, 276), (314, 308), (260, 264), (314, 308), (314, 308), (314, 308)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data86.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1142,1148),[3, 192]⟩,
  ⟨(1144,1148),[6, 28, 256, 384]⟩,
  ⟨(1167,1173),[112]⟩,
  ⟨(1240,1244),[1]⟩,
  ⟨(1668,1670),[5, 320]⟩,
  ⟨(1668,1672),[26, 128]⟩,
  ⟨(1691,1695),[176]⟩,
  ⟨(1693,1695),[108]⟩,
  ⟨(1764,1766),[2]⟩,
  ⟨(1764,1768),[257]⟩,
  ⟨(2188,2198),[25, 64]⟩,
  ⟨(2211,2223),[172, 304]⟩,
  ⟨(2213,2223),[106]⟩,
  ⟨(2284,2294),[4, 258]⟩,
  ⟨(2284,2296),[129]⟩,
  ⟨(2453,2478),[8, 9, 10, 12, 16, 136, 264]⟩,
  ⟨(2454,2477),[96]⟩,
  ⟨(2454,2479),[32, 33, 34, 36, 56, 160, 288]⟩,
  ⟨(2455,2478),[72]⟩,
  ⟨(2731,2751),[48, 170, 300]⟩,
  ⟨(2733,2749),[105]⟩,
  ⟨(2804,2822),[24, 65, 130, 260]⟩,
  ⟨(3081,3094),[11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 137, 138, 139, 140, 141, 142, 144, 145, 146, 148, 265, 266, 267, 268, 269, 270, 272, 273, 274, 276, 392, 393, 394, 396, 400]⟩,
  ⟨(3082,3093),[97, 98, 99, 100, 101, 102, 120, 121, 122, 124, 224, 225, 226, 228, 248, 352, 353, 354, 356, 376, 480]⟩,
  ⟨(3082,3095),[35, 37, 38, 39, 57, 58, 59, 60, 61, 62, 161, 162, 163, 164, 165, 166, 184, 185, 186, 188, 289, 290, 291, 292, 293, 294, 312, 313, 314, 316, 416, 417, 418, 420, 440]⟩,
  ⟨(3083,3094),[73, 74, 75, 76, 77, 78, 80, 81, 82, 84, 200, 201, 202, 204, 208, 328, 329, 330, 332, 336, 456]⟩,
  ⟨(3251,3277),[169]⟩,
  ⟨(3251,3279),[44, 298]⟩,
  ⟨(3324,3348),[66]⟩,
  ⟨(3324,3350),[132, 280]⟩,
  ⟨(3347,3375),[49]⟩,
  ⟨(3349,3373),[104]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100000100010000170001170101000017000117011701147f01177f1701000017000117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3709,3710),[23, 103, 123, 125, 126, 127, 143, 147, 149, 150, 151, 227, 229, 230, 231, 249, 250, 251, 252, 253, 254, 271, 275, 277, 278, 279, 355, 357, 358, 359, 377, 378, 379, 380, 381, 382, 395, 397, 398, 399, 401, 402, 403, 404, 405, 406, 481, 482, 483, 484, 485, 486, 504, 505, 506, 508]⟩,
  ⟨(3710,3711),[63, 79, 83, 85, 86, 87, 167, 187, 189, 190, 191, 203, 205, 206, 207, 209, 210, 211, 212, 213, 214, 295, 315, 317, 318, 319, 331, 333, 334, 335, 337, 338, 339, 340, 341, 342, 419, 421, 422, 423, 441, 442, 443, 444, 445, 446, 457, 458, 459, 460, 461, 462, 464, 465, 466, 468]⟩,
  ⟨(3771,3805),[297]⟩,
  ⟨(3771,3807),[42]⟩,
  ⟨(3844,3876),[68]⟩,
  ⟨(3844,3878),[152]⟩,
  ⟨(3867,3901),[50, 168]⟩,
  ⟨(3867,3903),[45]⟩,
  ⟨(3869,3901),[360]⟩,
  ⟨(4279,4341),[40]⟩,
  ⟨(4291,4333),[41]⟩,
  ⟨(4325,4338),[255, 383, 487, 507, 509, 510, 511]⟩,
  ⟨(4326,4337),[407]⟩,
  ⟨(4326,4339),[215, 343, 463, 467, 469, 470, 471]⟩,
  ⟨(4327,4338),[447]⟩,
  ⟨(4364,4404),[88]⟩,
  ⟨(4387,4429),[46, 52, 296, 424]⟩,
  ⟨(4387,4431),[43]⟩,
  ⟨(4389,4429),[232]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2488
