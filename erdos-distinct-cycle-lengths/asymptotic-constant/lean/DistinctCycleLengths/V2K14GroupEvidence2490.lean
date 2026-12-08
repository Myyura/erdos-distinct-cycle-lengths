module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis21

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2490
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(355, 350), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (255, 257), (243, 245), (355, 350), (355, 350), (315, 318), (255, 257), (355, 350), (243, 245), (355, 350), (355, 350), (321, 316)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data85.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1182),[112, 192]⟩,
  ⟨(1180,1186),[1, 3]⟩,
  ⟨(1190,1196),[28]⟩,
  ⟨(1214,1220),[6, 256, 384]⟩,
  ⟨(1666,1672),[108]⟩,
  ⟨(1690,1696),[320]⟩,
  ⟨(1694,1696),[5, 257]⟩,
  ⟨(1704,1706),[26]⟩,
  ⟨(1728,1730),[2, 128, 176]⟩,
  ⟨(2176,2186),[106]⟩,
  ⟨(2182,2184),[25]⟩,
  ⟨(2200,2210),[64]⟩,
  ⟨(2206,2208),[129]⟩,
  ⟨(2216,2218),[172]⟩,
  ⟨(2240,2242),[4, 258, 304]⟩,
  ⟨(2343,2362),[72, 96]⟩,
  ⟨(2349,2360),[9, 33]⟩,
  ⟨(2383,2394),[8, 10, 12, 16, 32, 34, 36, 56, 136, 160, 264, 288]⟩,
  ⟨(2652,2666),[105]⟩,
  ⟨(2676,2690),[65]⟩,
  ⟨(2726,2732),[24, 170, 300]⟩,
  ⟨(2750,2756),[48, 130, 260]⟩,
  ⟨(3019,3028),[73, 75, 77, 81, 97, 99, 101, 121, 201, 225, 329, 353]⟩,
  ⟨(3053,3062),[74, 76, 78, 80, 82, 84, 98, 100, 102, 120, 122, 124, 200, 202, 204, 208, 224, 226, 228, 248, 328, 330, 332, 336, 352, 354, 356, 376, 456, 480]⟩,
  ⟨(3059,3060),[11, 13, 15, 17, 19, 21, 35, 37, 39, 57, 59, 61, 137, 139, 141, 145, 161, 163, 165, 185, 265, 267, 269, 273, 289, 291, 293, 313, 393, 417]⟩,
  ⟨(3093,3094),[14, 18, 20, 22, 38, 58, 60, 62, 138, 140, 142, 144, 146, 148, 162, 164, 166, 184, 186, 188, 266, 268, 270, 272, 274, 276, 290, 292, 294, 312, 314, 316, 392, 394, 396, 400, 416, 418, 420, 440]⟩,
  ⟨(3196,3214),[104]⟩,
  ⟨(3202,3212),[169]⟩,
  ⟨(3220,3238),[66]⟩,
  ⟨(3226,3236),[49]⟩,
  ⟨(3236,3246),[44, 280, 298]⟩,
  ⟨(3260,3270),[132]⟩,
  ⟨(3706,3728),[360]⟩,
  ⟨(3712,3726),[45, 297]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100000100010000170001170101000117000117011701167f01177f1701000017000117011701167f00177f171701177f00177f077f0330ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3728,3729),[79, 83, 85, 87, 103, 123, 125, 127, 203, 205, 207, 209, 211, 213, 227, 229, 231, 249, 251, 253, 331, 333, 335, 337, 339, 341, 355, 357, 359, 377, 379, 381, 457, 459, 461, 465, 481, 483, 485, 505]⟩,
  ⟨(3730,3752),[68]⟩,
  ⟨(3746,3760),[42, 152, 168]⟩,
  ⟨(3760,3769),[23, 63, 143, 147, 149, 151, 167, 187, 189, 191, 271, 275, 277, 279, 295, 315, 317, 319, 395, 397, 399, 401, 403, 405, 419, 421, 423, 441, 443, 445]⟩,
  ⟨(3762,3763),[86, 126, 206, 210, 212, 214, 230, 250, 252, 254, 334, 338, 340, 342, 358, 378, 380, 382, 458, 460, 462, 464, 466, 468, 482, 484, 486, 504, 506, 508]⟩,
  ⟨(3770,3784),[50]⟩,
  ⟨(3794,3803),[150, 190, 278, 318, 398, 402, 404, 406, 422, 442, 444, 446]⟩,
  ⟨(4056,4088),[40]⟩,
  ⟨(4216,4242),[88, 232]⟩,
  ⟨(4222,4240),[41, 43]⟩,
  ⟨(4256,4274),[46, 296, 424]⟩,
  ⟨(4280,4298),[52]⟩,
  ⟨(4428,4439),[215, 255, 343, 383, 463, 467, 469, 471, 487, 507, 509, 511]⟩,
  ⟨(4460,4479),[407, 447]⟩,
  ⟨(4462,4473),[470, 510]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100000100010000170001170101000117000117011701167f01177f1701000017000117011701167f00177f171701177f00177f077f0330ff177fff7e = some 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2490
