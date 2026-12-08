module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2752
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 284), (277, 273), (277, 273), (272, 267), (272, 267), (277, 273), (272, 267), (277, 273), (272, 267), (272, 267), (277, 273), (272, 267), (277, 273), (277, 273), (274, 270), (288, 284), (272, 267), (288, 284), (288, 284), (275, 270), (288, 284), (288, 284), (288, 284), (288, 284)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data91.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1102,1120),[9, 36]⟩,
  ⟨(1108,1125),[1, 2, 336, 416]⟩,
  ⟨(1114,1130),[6, 72]⟩,
  ⟨(1642,1669),[8, 388]⟩,
  ⟨(1648,1674),[3, 34, 65, 240]⟩,
  ⟨(1654,1679),[4, 280]⟩,
  ⟨(2182,2218),[10, 212]⟩,
  ⟨(2188,2223),[32, 64, 273, 386]⟩,
  ⟨(2194,2228),[5, 184]⟩,
  ⟨(2435,2476),[129, 136, 192]⟩,
  ⟨(2435,2477),[400]⟩,
  ⟨(2441,2481),[128]⟩,
  ⟨(2441,2482),[18, 20, 48]⟩,
  ⟨(2447,2486),[130, 132, 160]⟩,
  ⟨(2447,2487),[16]⟩,
  ⟨(2453,2491),[256]⟩,
  ⟨(2453,2492),[17, 24, 80]⟩,
  ⟨(2728,2772),[12, 33, 66, 156, 177, 210, 272, 384]⟩,
  ⟨(3003,3052),[135, 142, 163, 165, 170, 172, 198, 201, 226, 228]⟩,
  ⟨(3003,3053),[406, 409, 434, 436, 465, 472]⟩,
  ⟨(3009,3057),[131, 133, 134, 137, 138, 140, 161, 162, 164, 168, 193, 194, 196, 200, 224, 259, 261, 266, 268, 289, 296, 322, 324, 352]⟩,
  ⟨(3009,3058),[27, 29, 54, 57, 83, 85, 90, 92, 113, 120, 401, 402, 404, 408, 432, 464]⟩,
  ⟨(3015,3062),[139, 141, 166, 169, 195, 197, 202, 204, 225, 232, 257, 258, 260, 264, 288, 320]⟩,
  ⟨(3015,3063),[19, 21, 22, 25, 26, 28, 49, 50, 52, 56, 81, 82, 84, 88, 112, 403, 405, 410, 412, 433, 440, 466, 468, 496]⟩,
  ⟨(3021,3067),[262, 265, 290, 292, 321, 328]⟩,
  ⟨(3021,3068),[23, 30, 51, 53, 58, 60, 86, 89, 114, 116]⟩,
  ⟨(3262,3316),[40, 149]⟩,
  ⟨(3268,3321),[176, 208, 274, 385]⟩,
  ⟨(3274,3326),[68, 154]⟩,
  ⟨(3571,3628),[207, 235, 237]⟩,
  ⟨(3571,3629),[415, 443, 445, 471, 478, 499, 501, 506, 508]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x142900004197000029170001977f00170000000100010117000001170107177f000129170015977f0103177f14207fff01170000177f0117177f01177fff177e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3577,3633),[143, 167, 171, 173, 174, 199, 203, 205, 206, 227, 229, 230, 233, 234, 236, 295, 302, 331, 333, 358, 361]⟩,
  ⟨(3577,3634),[63, 119, 126, 407, 411, 413, 414, 435, 437, 438, 441, 442, 444, 467, 469, 470, 473, 474, 476, 497, 498, 500, 504]⟩,
  ⟨(3583,3638),[175, 231, 238, 263, 267, 269, 270, 291, 293, 294, 297, 298, 300, 323, 325, 326, 329, 330, 332, 353, 354, 356, 360]⟩,
  ⟨(3583,3639),[31, 55, 59, 61, 62, 87, 91, 93, 94, 115, 117, 118, 121, 122, 124, 439, 446, 475, 477, 502, 505]⟩,
  ⟨(3589,3643),[271, 299, 301, 327, 334, 355, 357, 362, 364]⟩,
  ⟨(3589,3644),[95, 123, 125]⟩,
  ⟨(3802,3865),[148, 392]⟩,
  ⟨(3808,3870),[96, 147, 178, 209]⟩,
  ⟨(3814,3875),[152, 276]⟩,
  ⟨(4145,4209),[239, 367]⟩,
  ⟨(4145,4210),[447, 479, 503, 507, 509, 510]⟩,
  ⟨(4151,4214),[303, 335, 359, 363, 365, 366]⟩,
  ⟨(4151,4215),[127, 511]⟩,
  ⟨(4320,4392),[144]⟩,
  ⟨(4342,4414),[150, 216]⟩,
  ⟨(4348,4419),[145, 146, 304, 448]⟩,
  ⟨(4354,4424),[153, 180]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x142900004197000029170001977f00170000000100010117000001170107177f000129170015977f0103177f14207fff01170000177f0117177f01177fff177e = some 0xffff0000ffff0001ffff0001ffff01170000ffff0001ffff0001ffff0117ffff0001ffff0117ffff0117ffff177fffffffff0001ffff0117ffff0117ffff177e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xffff0000ffff0001ffff0001ffff01170000ffff0001ffff0001ffff0117ffff0001ffff0117ffff0117ffff177fffffffff0001ffff0117ffff0117ffff177e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2752
