module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1691
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(278, 279), (278, 279), (302, 303), (278, 279), (302, 303), (278, 279), (302, 303), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (278, 279), (302, 303), (302, 303), (278, 279), (302, 303), (302, 303), (302, 303), (278, 279), (278, 279), (278, 279)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data28.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1116),[1, 6]⟩,
  ⟨(1438,1443),[4, 8, 16, 105, 128, 210, 256, 288]⟩,
  ⟨(1994,2001),[2, 9, 22, 104, 134, 212, 257, 289]⟩,
  ⟨(2224,2232),[64]⟩,
  ⟨(2272,2280),[18, 20, 32, 33, 82, 84, 96, 97, 130, 132, 194, 196, 264, 265, 328, 329]⟩,
  ⟨(2320,2328),[12, 24, 121, 187, 260, 384, 416, 498]⟩,
  ⟨(2550,2559),[41, 68, 72, 80, 146, 192, 320, 352]⟩,
  ⟨(2598,2607),[26, 28, 112, 113, 160, 161, 171, 173, 268, 269, 370, 372, 386, 388, 410, 411]⟩,
  ⟨(2876,2886),[10, 13, 25, 30, 45, 114, 115, 116, 117, 120, 127, 150, 154, 162, 163, 164, 165, 169, 186, 189, 200, 208, 258, 261, 282, 283, 284, 285, 297, 336, 356, 360, 368, 385, 390, 394, 395, 396, 397, 402, 417, 422, 499, 500]⟩,
  ⟨(3106,3117),[40, 66, 73, 86, 148, 198, 321, 353]⟩,
  ⟨(3154,3165),[27, 29, 36, 37, 59, 61, 100, 101, 118, 119, 123, 125, 138, 140, 166, 167, 170, 172, 178, 179, 202, 204, 242, 243, 266, 267, 274, 276, 280, 281, 338, 340, 344, 345, 371, 373, 387, 389, 392, 393, 412, 413, 418, 420, 456, 457, 482, 484]⟩,
  ⟨(3432,3444),[11, 31, 43, 44, 57, 76, 88, 126, 155, 156, 168, 175, 188, 201, 206, 251, 259, 324, 337, 342, 354, 357, 369, 374, 391, 403, 404, 423, 434, 448, 480, 501]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3c001500000301000400d73c1c3fff007f013703570313000002033f143f3f080c0000001557553c0cbfff1c541455ebff0333015513152a003b33ff553f56 := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3710,3723),[34, 35, 58, 60, 98, 99, 122, 124, 139, 141, 180, 181, 203, 205, 244, 245, 275, 277, 286, 287, 339, 341, 350, 351, 398, 399, 419, 421, 462, 463, 483, 485]⟩,
  ⟨(3758,3771),[158, 185, 216, 255, 301, 313, 364, 376, 406, 425, 438, 442, 464, 488, 496, 507]⟩,
  ⟨(3988,4002),[42, 50, 51, 52, 53, 56, 63, 74, 77, 89, 94, 157, 174, 207, 226, 227, 228, 229, 250, 253, 322, 325, 343, 346, 347, 348, 349, 355, 375, 405, 435, 436, 449, 454, 458, 459, 460, 461, 481, 486]⟩,
  ⟨(4036,4050),[182, 183, 246, 247, 315, 317, 379, 381, 408, 409, 426, 428, 472, 473, 490, 492]⟩,
  ⟨(4314,4329),[159, 184, 217, 254, 299, 319, 362, 382, 407, 431, 439, 444, 465, 494, 497, 509]⟩,
  ⟨(4544,4560),[62, 75, 95, 252, 323, 437, 455, 487]⟩,
  ⟨(4640,4656),[441, 446, 504, 511]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x3c001500000301000400d73c1c3fff007f013703570313000002033f143f3f080c0000001557553c0cbfff1c541455ebff0333015513152a003b33ff553f56 = some 0xa93f55ff0303ffc356fc96ff3ffcffff69ff153fffff033faa002a03ff3c3f3ffcfc003c0315ff553ffcfffffc543c55ffff033fc3553f15ff3c3f3fff553f56 := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xa93f55ff0303ffc356fc96ff3ffcffff69ff153fffff033faa002a03ff3c3f3ffcfc003c0315ff553ffcfffffc543c55ffff033fc3553f15ff3c3f3fff553f56
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1691
