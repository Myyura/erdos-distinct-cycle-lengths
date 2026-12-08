module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis25

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2224
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 284), (277, 273), (277, 273), (272, 267), (272, 267), (277, 273), (277, 273), (277, 273), (277, 273), (272, 267), (272, 267), (272, 267), (272, 267), (277, 273), (272, 267), (288, 284), (272, 267), (277, 273), (288, 284), (288, 284), (288, 284), (288, 284), (288, 284), (288, 284)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data101.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1102,1120),[9, 20]⟩,
  ⟨(1108,1125),[2, 32, 257, 464]⟩,
  ⟨(1114,1130),[6, 40]⟩,
  ⟨(1642,1669),[264, 452]⟩,
  ⟨(1648,1674),[18, 33, 34, 209]⟩,
  ⟨(1654,1679),[4, 8]⟩,
  ⟨(2148,2186),[128]⟩,
  ⟨(2172,2206),[64]⟩,
  ⟨(2182,2218),[197, 216]⟩,
  ⟨(2188,2223),[1, 16, 288, 450]⟩,
  ⟨(2194,2228),[10, 36]⟩,
  ⟨(2716,2762),[134, 137, 146, 148, 161, 168, 204]⟩,
  ⟨(2722,2767),[129, 130, 132, 136, 144, 160, 322, 324, 336, 385, 392, 416]⟩,
  ⟨(2728,2772),[3, 48, 67, 69, 74, 76, 81, 88, 98, 100, 112, 131, 133, 138, 140, 145, 152, 162, 164, 176, 195, 240, 256, 320, 384, 448]⟩,
  ⟨(2734,2777),[65, 66, 68, 72, 80, 96, 321, 328, 352, 386, 388, 400]⟩,
  ⟨(2740,2782),[12, 70, 73, 82, 84, 97, 104]⟩,
  ⟨(3262,3316),[202, 228]⟩,
  ⟨(3268,3321),[193, 208, 258, 480]⟩,
  ⟨(3274,3326),[5, 24]⟩,
  ⟨(3284,3338),[143, 155, 157, 167, 174, 179, 181, 186, 188]⟩,
  ⟨(3290,3343),[135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 331, 333, 342, 345, 355, 357, 362, 364, 369, 376, 391, 398, 403, 405, 410, 412, 422, 425, 434, 436]⟩,
  ⟨(3296,3348),[87, 94, 107, 109, 118, 121, 151, 158, 171, 173, 182, 185, 323, 325, 326, 329, 330, 332, 337, 338, 340, 344, 353, 354, 356, 360, 368, 387, 389, 390, 393, 394, 396, 401, 402, 404, 408, 417, 418, 420, 424, 432]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10001001500150357153f57ff0103153f03573f7f0000000100000107000100100103142a177f7fff7fffffff024129174197177f000101170115177e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3302,3353),[71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 327, 334, 339, 341, 346, 348, 358, 361, 370, 372, 395, 397, 406, 409, 419, 421, 426, 428, 433, 440]⟩,
  ⟨(3308,3358),[79, 91, 93, 103, 110, 115, 117, 122, 124]⟩,
  ⟨(3802,3865),[196, 200]⟩,
  ⟨(3808,3870),[17, 210, 225, 226]⟩,
  ⟨(3814,3875),[260, 456]⟩,
  ⟨(3858,3919),[159, 175, 183, 187, 189, 190, 351, 375, 382, 431, 443, 445]⟩,
  ⟨(3864,3924),[127, 191, 335, 343, 347, 349, 350, 359, 363, 365, 366, 371, 373, 374, 377, 378, 380, 399, 407, 411, 413, 414, 423, 427, 429, 430, 435, 437, 438, 441, 442, 444]⟩,
  ⟨(3870,3929),[95, 111, 119, 123, 125, 126, 367, 379, 381, 415, 439, 446]⟩,
  ⟨(4342,4414),[198, 232]⟩,
  ⟨(4348,4419),[194, 224, 272, 449]⟩,
  ⟨(4354,4424),[201, 212]⟩,
  ⟨(4432,4500),[383, 447]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x10001001500150357153f57ff0103153f03573f7f0000000100000107000100100103142a177f7fff7fffffff024129174197177f000101170115177e = some 0x100010117ffffffffffffffffffffffffffffffff0000000100010117000101170117177effffffffffffffffffffffffffffffff000101170117177e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x100010117ffffffffffffffffffffffffffffffff0000000100010117000101170117177effffffffffffffffffffffffffffffff000101170117177e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2224
