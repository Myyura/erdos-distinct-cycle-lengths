module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2494
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 292), (312, 315), (264, 267), (312, 315), (264, 267), (266, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (296, 292), (296, 292), (296, 292), (264, 267), (344, 340), (264, 267), (296, 292), (296, 292), (296, 292)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data79.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1120),[1, 3, 6, 192]⟩,
  ⟨(1118,1122),[384]⟩,
  ⟨(1166,1168),[28, 112]⟩,
  ⟨(1214,1216),[256]⟩,
  ⟨(1648,1652),[2, 5, 108]⟩,
  ⟨(1650,1652),[320]⟩,
  ⟨(1696,1700),[26, 176]⟩,
  ⟨(1744,1748),[257]⟩,
  ⟨(1746,1748),[128]⟩,
  ⟨(2176,2186),[4, 106, 172]⟩,
  ⟨(2224,2234),[25]⟩,
  ⟨(2226,2234),[304]⟩,
  ⟨(2272,2282),[258]⟩,
  ⟨(2274,2282),[64, 129]⟩,
  ⟨(2456,2476),[32, 33, 34, 36, 72, 136, 288]⟩,
  ⟨(2458,2476),[8, 9, 10, 12, 96, 160, 264]⟩,
  ⟨(2504,2524),[56]⟩,
  ⟨(2506,2524),[16]⟩,
  ⟨(2704,2720),[105, 170]⟩,
  ⟨(2706,2720),[300]⟩,
  ⟨(2752,2768),[24]⟩,
  ⟨(2800,2816),[260]⟩,
  ⟨(2802,2816),[65, 130]⟩,
  ⟨(2850,2864),[48]⟩,
  ⟨(3048,3060),[35, 37, 38, 39, 73, 74, 75, 76, 77, 78, 137, 138, 139, 140, 141, 142, 224, 225, 226, 228, 289, 290, 291, 292, 293, 294, 328, 329, 330, 332, 392, 393, 394, 396, 480]⟩,
  ⟨(3050,3060),[11, 13, 14, 15, 97, 98, 99, 100, 101, 102, 161, 162, 163, 164, 165, 166, 200, 201, 202, 204, 265, 266, 267, 268, 269, 270, 352, 353, 354, 356, 416, 417, 418, 420, 456]⟩,
  ⟨(3096,3108),[57, 58, 59, 60, 61, 62, 80, 81, 82, 84, 144, 145, 146, 148, 248, 312, 313, 314, 316, 336, 400]⟩,
  ⟨(3098,3108),[17, 18, 19, 20, 21, 22, 120, 121, 122, 124, 184, 185, 186, 188, 208, 272, 273, 274, 276, 376, 440]⟩,
  ⟨(3232,3254),[104, 169]⟩,
  ⟨(3234,3254),[298]⟩,
  ⟨(3330,3350),[44, 66, 132]⟩,
  ⟨(3376,3398),[280]⟩,
  ⟨(3378,3398),[49]⟩,
  ⟨(3640,3644),[79, 143, 227, 229, 230, 231, 295, 331, 333, 334, 335, 395, 397, 398, 399, 481, 482, 483, 484, 485, 486]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x7f00000100010000170001ff01010000170001ff01170114ff01177f17010000ff000117011701167f0017ff171701177f0017ff077f0310ff177fff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3642,3644),[103, 167, 203, 205, 206, 207, 271, 355, 357, 358, 359, 419, 421, 422, 423, 457, 458, 459, 460, 461, 462]⟩,
  ⟨(3688,3692),[63, 83, 85, 86, 87, 147, 149, 150, 151, 249, 250, 251, 252, 253, 254, 315, 317, 318, 319, 337, 338, 339, 340, 341, 342, 401, 402, 403, 404, 405, 406, 504, 505, 506, 508]⟩,
  ⟨(3690,3692),[23, 123, 125, 126, 127, 187, 189, 190, 191, 209, 210, 211, 212, 213, 214, 275, 277, 278, 279, 377, 378, 379, 380, 381, 382, 441, 442, 443, 444, 445, 446, 464, 465, 466, 468]⟩,
  ⟨(3760,3788),[168]⟩,
  ⟨(3762,3788),[297]⟩,
  ⟨(3856,3884),[360]⟩,
  ⟨(3858,3884),[42, 45, 68]⟩,
  ⟨(3906,3932),[50, 152]⟩,
  ⟨(4228,4232),[487]⟩,
  ⟨(4228,4234),[463]⟩,
  ⟨(4276,4280),[255, 343, 407, 507, 509, 510, 511]⟩,
  ⟨(4276,4282),[215, 383, 447, 467, 469, 470, 471]⟩,
  ⟨(4290,4322),[296]⟩,
  ⟨(4322,4368),[40]⟩,
  ⟨(4384,4418),[424]⟩,
  ⟨(4386,4418),[41, 43, 46, 232]⟩,
  ⟨(4434,4466),[52, 88]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x7f00000100010000170001ff01010000170001ff01170114ff01177f17010000ff000117011701167f0017ff171701177f0017ff077f0310ff177fff7e = some 0xff0000ff00ffff00ff0001ff00ffff01ff0001ff00ffff01ff0117ff01ffff17ff0001ff00ffff01ff0117ff01ffff17ff0117ff01ffff17ff177fff17ffff7e := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2494
