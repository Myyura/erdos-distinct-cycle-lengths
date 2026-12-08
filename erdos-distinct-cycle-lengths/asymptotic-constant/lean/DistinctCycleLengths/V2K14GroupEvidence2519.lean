module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2519
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280), (277, 280)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data43.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1120),[1, 2, 6, 9, 84, 168]⟩,
  ⟨(1662,1680),[4, 8, 16, 32, 82, 161, 320, 384]⟩,
  ⟨(2216,2240),[17, 18, 20, 22, 33, 34, 40, 41, 64, 66, 68, 80, 128, 129, 136, 160, 256, 272, 274, 276, 288, 289, 296, 322, 324, 326, 385, 392, 393, 468, 488]⟩,
  ⟨(2770,2800),[19, 21, 23, 24, 35, 36, 42, 43, 48, 49, 50, 51, 52, 53, 56, 58, 60, 65, 67, 69, 70, 96, 97, 104, 130, 131, 137, 138, 144, 146, 148, 192, 257, 258, 278, 297, 304, 340, 352, 354, 356, 372, 373, 380, 400, 401, 408, 424, 440, 442, 444, 448, 449, 450, 451, 452, 453, 456, 458, 460, 466, 469, 476, 477, 481, 490, 492, 494]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x55023034153f1500010001030303103000150010005500010303005500070000000000000001000001030015070f000001030015007f153f0f1f01ff0356 := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3324,3360),[26, 28, 30, 37, 44, 45, 54, 55, 57, 59, 61, 62, 71, 72, 74, 76, 98, 99, 100, 101, 102, 103, 105, 106, 108, 110, 112, 132, 133, 139, 140, 145, 147, 149, 150, 152, 153, 154, 155, 156, 157, 176, 193, 194, 196, 198, 200, 201, 259, 260, 264, 305, 306, 308, 310, 312, 313, 338, 341, 342, 353, 355, 357, 358, 360, 361, 362, 363, 364, 365, 370, 371, 378, 381, 402, 403, 404, 405, 406, 407, 409, 410, 412, 414, 417, 425, 426, 433, 435, 437, 446, 454, 455, 457, 459, 461, 462, 464, 467, 474, 475, 480, 483, 485, 487, 508]⟩,
  ⟨(3878,3920),[63, 78, 107, 109, 111, 113, 120, 121, 141, 151, 158, 159, 178, 180, 182, 195, 197, 199, 202, 203, 204, 205, 206, 207, 208, 209, 216, 224, 226, 228, 261, 266, 307, 309, 311, 314, 315, 316, 317, 318, 319, 339, 343, 348, 359, 366, 367, 368, 369, 376, 379, 411, 413, 415, 419, 427, 428, 432, 434, 436, 439, 463, 465, 472, 473, 482, 484, 486, 501, 506, 509, 510]⟩,
  ⟨(4432,4480),[217, 230, 268, 346, 350, 377, 421, 429, 438, 496, 499, 503, 507, 511]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x55023034153f1500010001030303103000150010005500010303005500070000000000000001000001030015070f000001030015007f153f0f1f01ff0356 = some 0xfca955ff3f3fffff55ff3f2affff03033f3fffff54fc0055ffff03030055153f000000550303ffff00550103ffff3f3f0303ffff001555ffffff3f3f55ff0356 := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xfca955ff3f3fffff55ff3f2affff03033f3fffff54fc0055ffff03030055153f000000550303ffff00550103ffff3f3f0303ffff001555ffffff3f3f55ff0356
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2519
