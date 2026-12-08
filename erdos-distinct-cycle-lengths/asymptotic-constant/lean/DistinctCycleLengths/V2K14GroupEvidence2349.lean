module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2349
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 283), (272, 267), (276, 274), (276, 274), (272, 267), (276, 274), (276, 274), (276, 274), (276, 274), (272, 267), (272, 267), (272, 267), (272, 267), (272, 267), (276, 274), (288, 283), (272, 267), (276, 274), (288, 283), (288, 283), (288, 283), (288, 283), (288, 283), (288, 283)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data90.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1120),[9, 20]⟩,
  ⟨(1107,1124),[2, 32, 321, 400]⟩,
  ⟨(1114,1128),[6, 40]⟩,
  ⟨(1641,1668),[328, 388]⟩,
  ⟨(1648,1672),[18, 33, 34, 209]⟩,
  ⟨(1655,1676),[4, 8]⟩,
  ⟨(2182,2216),[197, 216]⟩,
  ⟨(2189,2220),[1, 16, 352, 386]⟩,
  ⟨(2196,2224),[10, 36]⟩,
  ⟨(2433,2472),[128]⟩,
  ⟨(2440,2476),[129, 130, 132, 136, 144, 160]⟩,
  ⟨(2447,2480),[256, 448]⟩,
  ⟨(2454,2484),[65, 66, 68, 72, 80, 96]⟩,
  ⟨(2461,2488),[64]⟩,
  ⟨(2716,2760),[204]⟩,
  ⟨(2730,2768),[3, 48, 195, 240, 320, 384]⟩,
  ⟨(2744,2776),[12]⟩,
  ⟨(2999,3048),[134, 137, 146, 148, 161, 168]⟩,
  ⟨(3006,3052),[135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 258, 260, 272, 449, 456, 480]⟩,
  ⟨(3013,3056),[67, 69, 74, 76, 81, 88, 98, 100, 112, 131, 133, 138, 140, 145, 152, 162, 164, 176, 259, 261, 262, 265, 266, 268, 273, 274, 276, 280, 289, 290, 292, 296, 304, 451, 453, 454, 457, 458, 460, 465, 466, 468, 472, 481, 482, 484, 488, 496]⟩,
  ⟨(3020,3060),[71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 257, 264, 288, 450, 452, 464]⟩,
  ⟨(3027,3064),[70, 73, 82, 84, 97, 104]⟩,
  ⟨(3264,3312),[202, 228]⟩,
  ⟨(3271,3316),[193, 208, 322, 416]⟩,
  ⟨(3278,3320),[5, 24]⟩,
  ⟨(3565,3624),[143, 155, 157, 167, 174, 179, 181, 186, 188]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x101170117177f00000001000100150000000100000107000101170117177f000100100103142a153f57ff3f7fffff0117177f177f7fff000101170115177e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3572,3628),[159, 175, 183, 187, 189, 190, 267, 269, 278, 281, 291, 293, 298, 300, 305, 312, 455, 462, 467, 469, 474, 476, 486, 489, 498, 500]⟩,
  ⟨(3579,3632),[87, 94, 107, 109, 118, 121, 151, 158, 171, 173, 182, 185, 271, 279, 283, 285, 286, 295, 299, 301, 302, 307, 309, 310, 313, 314, 316, 463, 471, 475, 477, 478, 487, 491, 493, 494, 499, 501, 502, 505, 506, 508]⟩,
  ⟨(3586,3636),[95, 111, 119, 123, 125, 126, 263, 270, 275, 277, 282, 284, 294, 297, 306, 308, 459, 461, 470, 473, 483, 485, 490, 492, 497, 504]⟩,
  ⟨(3593,3640),[79, 91, 93, 103, 110, 115, 117, 122, 124]⟩,
  ⟨(3805,3860),[196, 200]⟩,
  ⟨(3812,3864),[17, 210, 225, 226]⟩,
  ⟨(3819,3868),[324, 392]⟩,
  ⟨(4138,4204),[287, 311, 318, 495, 507, 509]⟩,
  ⟨(4145,4208),[127, 191, 319, 511]⟩,
  ⟨(4152,4212),[303, 315, 317, 479, 503, 510]⟩,
  ⟨(4328,4384),[192]⟩,
  ⟨(4346,4408),[198, 232]⟩,
  ⟨(4353,4412),[194, 224, 336, 385]⟩,
  ⟨(4360,4416),[201, 212]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x101170117177f00000001000100150000000100000107000101170117177f000100100103142a153f57ff3f7fffff0117177f177f7fff000101170115177e = some 0xffffffffffffffff00000001000101170000000100010117ffffffffffffffff000101170117177fffffffffffffffffffffffffffffffff000101170117177e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xffffffffffffffff00000001000101170000000100010117ffffffffffffffff000101170117177fffffffffffffffffffffffffffffffff000101170117177e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2349
