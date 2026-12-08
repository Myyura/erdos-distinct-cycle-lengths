module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis09

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2296
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(149, 150), (135, 136), (135, 136), (135, 136), (135, 136), (135, 136), (149, 150), (135, 136), (149, 150), (135, 136), (135, 136), (135, 136), (149, 150), (135, 136), (135, 136), (135, 136), (149, 150), (135, 136), (135, 136), (149, 150), (135, 136), (135, 136), (149, 150), (149, 150)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data38.basis
def endpoints (i : Nat) := slots 2 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1144),[1, 3, 30, 32, 192, 384]⟩,
  ⟨(1648,1660),[4, 8]⟩,
  ⟨(1676,1688),[2, 29, 224, 320]⟩,
  ⟨(1946,1960),[64, 96, 112, 128, 256, 272, 304, 496]⟩,
  ⟨(2188,2204),[36, 392]⟩,
  ⟨(2216,2232),[28, 352]⟩,
  ⟨(2244,2260),[5, 6, 7, 9, 10, 11, 20, 21, 22, 24, 25, 26]⟩,
  ⟨(2272,2288),[16]⟩,
  ⟨(2458,2476),[100, 101, 102, 120, 264, 265, 266, 276]⟩,
  ⟨(2486,2504),[65, 97, 110, 129, 257, 270, 302, 494]⟩,
  ⟨(2542,2560),[80, 144, 160, 176, 288, 448, 464, 480]⟩,
  ⟨(2728,2748),[228, 328]⟩,
  ⟨(2784,2804),[37, 38, 39, 56, 57, 58, 393, 394, 395, 404, 405, 406]⟩,
  ⟨(2812,2832),[14, 17, 48, 400]⟩,
  ⟨(2840,2860),[23, 27]⟩,
  ⟨(3026,3048),[66, 98, 109, 130, 258, 269, 301, 493]⟩,
  ⟨(3054,3076),[68, 69, 70, 72, 73, 74, 84, 88, 103, 104, 105, 106, 116, 121, 122, 123, 132, 133, 134, 136, 137, 138, 148, 152, 164, 165, 166, 184, 260, 261, 262, 267, 277, 278, 279, 280, 292, 293, 294, 296, 297, 298, 308, 312, 456, 457, 458, 468, 484, 485, 486, 488, 489, 490, 500, 504]⟩,
  ⟨(3082,3104),[78, 142, 161, 174, 289, 449, 462, 481]⟩,
  ⟨(3268,3292),[356, 360]⟩,
  ⟨(3296,3320),[368]⟩,
  ⟨(3324,3348),[229, 230, 231, 248, 249, 250, 329, 330, 331, 340, 341, 342]⟩,
  ⟨(3352,3376),[13, 15, 18, 46, 49, 240, 336, 398, 401, 432]⟩,
  ⟨(3380,3404),[59, 407]⟩,
  ⟨(3566,3592),[92, 108, 124, 156, 268, 284, 300, 492]⟩,
  ⟨(3622,3648),[77, 141, 162, 173, 290, 450, 461, 482]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1117777001167070001000000f34f010001011100710f010111777711f17f77070100f10000000101016077111167771f1177f7111167770f0340f17ff7effe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3650,3676),[71, 75, 85, 86, 87, 89, 90, 91, 107, 117, 118, 119, 135, 139, 149, 150, 151, 153, 154, 155, 167, 168, 169, 170, 180, 185, 186, 187, 263, 281, 282, 283, 295, 299, 309, 310, 311, 313, 314, 315, 452, 453, 454, 459, 469, 470, 471, 472, 487, 491, 501, 502, 503, 505, 506, 507]⟩,
  ⟨(3836,3864),[366, 369]⟩,
  ⟨(3864,3892),[357, 358, 359, 361, 362, 363, 372, 373, 374, 376, 377, 378]⟩,
  ⟨(3892,3920),[45, 47, 50, 238, 241, 334, 337, 397, 399, 402, 430, 433]⟩,
  ⟨(3920,3948),[251, 343]⟩,
  ⟨(4162,4192),[76, 140, 172, 188, 316, 460, 476, 508]⟩,
  ⟨(4246,4276),[171, 181, 182, 183, 455, 473, 474, 475]⟩,
  ⟨(4320,4352),[364]⟩,
  ⟨(4376,4408),[365, 367, 370]⟩,
  ⟨(4432,4464),[237, 239, 242, 333, 335, 338, 429, 431, 434]⟩,
  ⟨(4460,4492),[375, 379]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1117777001167070001000000f34f010001011100710f010111777711f17f77070100f10000000101016077111167771f1177f7111167770f0340f17ff7effe = some 0x1ff17ff71ff17ff70007e00000f7ef010ff7fff100f7ef011ff17ff71ff17ff70f07e0f1000000011ff17ff71ff17ff71ff17ff71ff17ff70f07e0f17ff7effe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1ff17ff71ff17ff70007e00000f7ef010ff7fff100f7ef011ff17ff71ff17ff70f07e0f1000000011ff17ff71ff17ff71ff17ff71ff17ff70f07e0f17ff7effe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2296
