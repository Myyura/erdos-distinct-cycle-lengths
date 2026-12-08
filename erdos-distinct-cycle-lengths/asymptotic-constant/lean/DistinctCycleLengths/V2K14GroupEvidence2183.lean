module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2183
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 309), (312, 309), (312, 309), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285), (288, 285)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data28.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1152),[1, 6]⟩,
  ⟨(1425,1440),[16, 105, 128, 210, 288]⟩,
  ⟨(1473,1488),[4, 8, 256]⟩,
  ⟨(1995,2016),[22, 104, 134, 212, 289]⟩,
  ⟨(2043,2064),[2, 9, 257]⟩,
  ⟨(2280,2304),[82, 84, 121, 187, 194, 196, 328, 329, 416, 498]⟩,
  ⟨(2328,2352),[12, 18, 20, 24, 32, 33, 64, 96, 97, 130, 132, 260, 264, 265, 384]⟩,
  ⟨(2565,2592),[68, 171, 173, 268, 269, 370, 372, 410, 411]⟩,
  ⟨(2613,2640),[26, 28, 41, 72, 80, 112, 113, 146, 160, 161, 192, 320, 352, 386, 388]⟩,
  ⟨(2850,2880),[45, 120, 127, 150, 186, 189, 282, 283, 284, 285, 356, 394, 395, 396, 397, 417, 422, 499, 500]⟩,
  ⟨(2898,2928),[10, 13, 25, 30, 114, 115, 116, 117, 154, 162, 163, 164, 165, 169, 200, 208, 258, 261, 297, 336, 360, 368, 385, 390, 402]⟩,
  ⟨(3135,3168),[59, 61, 66, 170, 172, 266, 267, 344, 345, 371, 373, 412, 413, 456, 457, 482, 484]⟩,
  ⟨(3183,3216),[27, 29, 36, 37, 40, 73, 86, 100, 101, 118, 119, 123, 125, 138, 140, 148, 166, 167, 178, 179, 198, 202, 204, 242, 243, 274, 276, 280, 281, 321, 338, 340, 353, 387, 389, 392, 393, 418, 420]⟩,
  ⟨(3420,3456),[43, 44, 126, 188, 354, 357, 423, 501]⟩,
  ⟨(3468,3504),[11, 31, 57, 76, 88, 155, 156, 168, 175, 201, 206, 251, 259, 324, 337, 342, 369, 374, 391, 403, 404, 434, 448, 480]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3c001500000301000400d73c1c3fff007f013703570313000002033f143f3f080c0000001557553c0cbfff1c541455ebff0333015513152a003b33ff553f56 := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3705,3744),[58, 60, 255, 350, 351, 438, 462, 463, 483, 485]⟩,
  ⟨(3753,3792),[34, 35, 98, 99, 122, 124, 139, 141, 158, 180, 181, 185, 203, 205, 216, 244, 245, 275, 277, 286, 287, 301, 313, 339, 341, 364, 376, 398, 399, 406, 419, 421, 425, 442, 464, 488, 496, 507]⟩,
  ⟨(3990,4032),[42, 355, 472, 473]⟩,
  ⟨(4038,4080),[50, 51, 52, 53, 56, 63, 74, 77, 89, 94, 157, 174, 182, 183, 207, 226, 227, 228, 229, 246, 247, 250, 253, 315, 317, 322, 325, 343, 346, 347, 348, 349, 375, 379, 381, 405, 408, 409, 426, 428, 435, 436, 449, 454, 458, 459, 460, 461, 481, 486, 490, 492]⟩,
  ⟨(4275,4320),[254, 439]⟩,
  ⟨(4323,4368),[159, 184, 217, 299, 319, 362, 382, 407, 431, 444, 465, 494, 497, 509]⟩,
  ⟨(4608,4656),[62, 75, 95, 252, 323, 437, 441, 446, 455, 487, 504, 511]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2183
