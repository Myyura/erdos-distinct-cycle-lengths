module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2906
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 310), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data28.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1140,1144),[1, 6]⟩,
  ⟨(1425,1430),[8, 16, 105, 128, 210, 288]⟩,
  ⟨(1449,1454),[4, 256]⟩,
  ⟨(1995,2002),[9, 22, 104, 134, 212, 289]⟩,
  ⟨(2019,2026),[2, 257]⟩,
  ⟨(2280,2288),[24, 82, 84, 96, 97, 121, 187, 194, 196, 260, 328, 329, 416, 498]⟩,
  ⟨(2304,2312),[12, 18, 20, 32, 33, 64, 130, 132, 264, 265, 384]⟩,
  ⟨(2565,2574),[68, 112, 113, 171, 173, 268, 269, 320, 370, 372, 386, 388, 410, 411]⟩,
  ⟨(2589,2598),[26, 28, 41, 72, 80, 146, 160, 161, 192, 352]⟩,
  ⟨(2850,2860),[25, 30, 45, 120, 127, 150, 162, 163, 164, 165, 186, 189, 258, 261, 282, 283, 284, 285, 297, 336, 356, 394, 395, 396, 397, 402, 417, 422, 499, 500]⟩,
  ⟨(2874,2884),[10, 13, 114, 115, 116, 117, 154, 169, 200, 208, 360, 368, 385, 390]⟩,
  ⟨(3135,3146),[36, 37, 59, 61, 66, 118, 119, 170, 172, 178, 179, 202, 204, 266, 267, 274, 276, 321, 344, 345, 371, 373, 387, 389, 412, 413, 456, 457, 482, 484]⟩,
  ⟨(3159,3170),[27, 29, 40, 73, 86, 100, 101, 123, 125, 138, 140, 148, 166, 167, 198, 242, 243, 280, 281, 338, 340, 353, 392, 393, 418, 420]⟩,
  ⟨(3420,3432),[31, 43, 44, 76, 126, 188, 259, 337, 342, 354, 357, 403, 404, 423, 448, 501]⟩,
  ⟨(3444,3456),[11, 57, 88, 155, 156, 168, 175, 201, 206, 251, 324, 369, 374, 391, 434, 480]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3c001500000301000400d73c1c3fff007f013703570313000002033f143f3f080c0000001557553c0cbfff1c541455ebff0333015513152a003b33ff553f56 := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3705,3718),[34, 35, 58, 60, 158, 180, 181, 203, 205, 255, 275, 277, 313, 350, 351, 364, 425, 438, 462, 463, 464, 483, 485, 507]⟩,
  ⟨(3729,3742),[98, 99, 122, 124, 139, 141, 185, 216, 244, 245, 286, 287, 301, 339, 341, 376, 398, 399, 406, 419, 421, 442, 488, 496]⟩,
  ⟨(3990,4004),[42, 50, 51, 52, 53, 74, 77, 246, 247, 343, 355, 379, 381, 405, 449, 454, 472, 473, 490, 492]⟩,
  ⟨(4014,4028),[56, 63, 89, 94, 157, 174, 182, 183, 207, 226, 227, 228, 229, 250, 253, 315, 317, 322, 325, 346, 347, 348, 349, 375, 408, 409, 426, 428, 435, 436, 458, 459, 460, 461, 481, 486]⟩,
  ⟨(4275,4290),[159, 254, 319, 362, 431, 439, 465, 509]⟩,
  ⟨(4299,4314),[184, 217, 299, 382, 407, 444, 494, 497]⟩,
  ⟨(4560,4576),[75, 441, 446, 455]⟩,
  ⟨(4584,4600),[62, 95, 252, 323, 437, 487, 504, 511]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2906
