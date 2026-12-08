module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis20

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2605
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(328, 325), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (261, 263), (285, 287), (261, 263), (261, 263), (261, 263), (285, 287), (304, 301), (304, 301), (304, 301), (261, 263), (304, 301), (261, 263), (280, 277), (304, 301), (304, 301)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data80.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1130),[3, 6, 28, 112, 192, 384]⟩,
  ⟨(1152,1154),[1, 256]⟩,
  ⟨(1652,1654),[5, 108, 176, 257, 320]⟩,
  ⟨(1676,1678),[2, 128]⟩,
  ⟨(1700,1702),[26]⟩,
  ⟨(2174,2180),[129, 172, 258, 304]⟩,
  ⟨(2198,2204),[4, 64]⟩,
  ⟨(2222,2228),[25, 106]⟩,
  ⟨(2392,2405),[9, 10, 12, 36, 56, 72, 136, 264]⟩,
  ⟨(2416,2429),[8]⟩,
  ⟨(2440,2453),[16, 33, 34, 96, 160, 288]⟩,
  ⟨(2464,2477),[32]⟩,
  ⟨(2696,2706),[65, 130, 260, 300]⟩,
  ⟨(2720,2730),[48]⟩,
  ⟨(2744,2754),[105, 170]⟩,
  ⟨(2768,2778),[24]⟩,
  ⟨(3000,3007),[15, 21, 22, 39, 59, 61, 62, 75, 77, 78, 84, 101, 102, 121, 122, 124, 139, 141, 142, 148, 165, 166, 185, 186, 188, 201, 202, 204, 228, 248, 267, 269, 270, 276, 293, 294, 313, 314, 316, 329, 330, 332, 356, 376, 393, 394, 396, 420, 440, 456]⟩,
  ⟨(3024,3031),[11, 13, 14, 20, 37, 38, 57, 58, 60, 73, 74, 76, 100, 120, 137, 138, 140, 164, 184, 200, 265, 266, 268, 292, 312, 328, 392]⟩,
  ⟨(3048,3055),[19, 81, 82, 99, 145, 146, 163, 208, 225, 226, 273, 274, 291, 336, 353, 354, 400, 417, 418, 480]⟩,
  ⟨(3072,3079),[17, 18, 35, 80, 97, 98, 144, 161, 162, 224, 272, 289, 290, 352, 416]⟩,
  ⟨(3218,3232),[49, 66, 132]⟩,
  ⟨(3242,3256),[44]⟩,
  ⟨(3266,3280),[169, 280, 298]⟩,
  ⟨(3290,3304),[104]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100000100010000170001170101000017000117011701147f01177f1701000017000117011701167f00177f171701177f00177f077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3608,3609),[87, 127, 151, 191, 207, 213, 214, 231, 251, 253, 254, 279, 319, 335, 341, 342, 359, 379, 381, 382, 399, 405, 406, 423, 443, 445, 446, 459, 461, 462, 468, 485, 486, 505, 506, 508]⟩,
  ⟨(3632,3633),[23, 63, 79, 85, 86, 103, 123, 125, 126, 143, 149, 150, 167, 187, 189, 190, 203, 205, 206, 212, 229, 230, 249, 250, 252, 271, 277, 278, 295, 315, 317, 318, 331, 333, 334, 340, 357, 358, 377, 378, 380, 395, 397, 398, 404, 421, 422, 441, 442, 444, 457, 458, 460, 484, 504]⟩,
  ⟨(3656,3657),[211, 339, 403, 465, 466, 483]⟩,
  ⟨(3680,3681),[83, 147, 209, 210, 227, 275, 337, 338, 355, 401, 402, 419, 464, 481, 482]⟩,
  ⟨(3740,3758),[45, 50, 68]⟩,
  ⟨(3788,3806),[152, 297, 360]⟩,
  ⟨(3812,3830),[42, 168]⟩,
  ⟨(4211,4216),[471, 511]⟩,
  ⟨(4224,4256),[40]⟩,
  ⟨(4235,4240),[215, 255, 343, 383, 407, 447, 463, 469, 470, 487, 507, 509, 510]⟩,
  ⟨(4262,4284),[46, 52]⟩,
  ⟨(4283,4288),[467]⟩,
  ⟨(4310,4332),[43, 88, 232, 424]⟩,
  ⟨(4334,4356),[41, 296]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2605
