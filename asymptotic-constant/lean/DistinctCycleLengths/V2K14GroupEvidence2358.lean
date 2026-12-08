module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2358
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(290, 283), (272, 267), (272, 273), (272, 273), (272, 267), (272, 273), (272, 273), (272, 273), (272, 273), (272, 267), (272, 267), (272, 267), (272, 267), (272, 267), (272, 273), (290, 283), (272, 267), (272, 273), (290, 283), (290, 283), (290, 283), (290, 283), (290, 283), (290, 283)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data90.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1124),[9, 20]⟩,
  ⟨(1106,1124),[2, 32, 321, 400]⟩,
  ⟨(1112,1124),[6, 40]⟩,
  ⟨(1640,1668),[328, 388]⟩,
  ⟨(1646,1668),[18, 33, 34, 209]⟩,
  ⟨(1652,1668),[4, 8]⟩,
  ⟨(2180,2212),[197, 216]⟩,
  ⟨(2186,2212),[1, 16, 352, 386]⟩,
  ⟨(2192,2212),[10, 36]⟩,
  ⟨(2431,2466),[128]⟩,
  ⟨(2437,2466),[129, 130, 132, 136, 144, 160]⟩,
  ⟨(2443,2466),[256, 448]⟩,
  ⟨(2449,2466),[65, 66, 68, 72, 80, 96]⟩,
  ⟨(2455,2466),[64]⟩,
  ⟨(2714,2756),[204]⟩,
  ⟨(2726,2756),[3, 48, 195, 240, 320, 384]⟩,
  ⟨(2738,2756),[12]⟩,
  ⟨(2997,3046),[134, 137, 146, 148, 161, 168]⟩,
  ⟨(3003,3046),[135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 258, 260, 272, 449, 456, 480]⟩,
  ⟨(3009,3046),[67, 69, 74, 76, 81, 88, 98, 100, 112, 131, 133, 138, 140, 145, 152, 162, 164, 176, 259, 261, 262, 265, 266, 268, 273, 274, 276, 280, 289, 290, 292, 296, 304, 451, 453, 454, 457, 458, 460, 465, 466, 468, 472, 481, 482, 484, 488, 496]⟩,
  ⟨(3015,3046),[71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 257, 264, 288, 450, 452, 464]⟩,
  ⟨(3021,3046),[70, 73, 82, 84, 97, 104]⟩,
  ⟨(3260,3300),[202, 228]⟩,
  ⟨(3266,3300),[193, 208, 322, 416]⟩,
  ⟨(3272,3300),[5, 24]⟩,
  ⟨(3563,3626),[143, 155, 157, 167, 174, 179, 181, 186, 188]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x101170117177f00000001000100150000000100000107000101170117177f000100100103142a153f57ff3f7fffff0117177f177f7fff000101170115177e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3569,3626),[159, 175, 183, 187, 189, 190, 267, 269, 278, 281, 291, 293, 298, 300, 305, 312, 455, 462, 467, 469, 474, 476, 486, 489, 498, 500]⟩,
  ⟨(3575,3626),[87, 94, 107, 109, 118, 121, 151, 158, 171, 173, 182, 185, 271, 279, 283, 285, 286, 295, 299, 301, 302, 307, 309, 310, 313, 314, 316, 463, 471, 475, 477, 478, 487, 491, 493, 494, 499, 501, 502, 505, 506, 508]⟩,
  ⟨(3581,3626),[95, 111, 119, 123, 125, 126, 263, 270, 275, 277, 282, 284, 294, 297, 306, 308, 459, 461, 470, 473, 483, 485, 490, 492, 497, 504]⟩,
  ⟨(3587,3626),[79, 91, 93, 103, 110, 115, 117, 122, 124]⟩,
  ⟨(3800,3844),[196, 200]⟩,
  ⟨(3806,3844),[17, 210, 225, 226]⟩,
  ⟨(3812,3844),[324, 392]⟩,
  ⟨(4135,4206),[287, 311, 318, 495, 507, 509]⟩,
  ⟨(4141,4206),[127, 191, 319, 511]⟩,
  ⟨(4147,4206),[303, 315, 317, 479, 503, 510]⟩,
  ⟨(4320,4352),[192]⟩,
  ⟨(4340,4388),[198, 232]⟩,
  ⟨(4346,4388),[194, 224, 336, 385]⟩,
  ⟨(4352,4388),[201, 212]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2358
