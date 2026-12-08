module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis11

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2704
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 268), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (268, 268), (268, 268), (284, 285), (268, 268), (268, 268), (284, 285), (284, 285), (284, 285), (284, 285), (268, 268), (284, 285), (284, 285), (284, 285), (268, 268), (284, 285), (284, 285), (268, 268), (284, 285)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data45.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1106),[18, 40, 464]⟩,
  ⟨(1120,1123),[32]⟩,
  ⟨(1404,1408),[64, 128]⟩,
  ⟨(1656,1659),[1, 4, 8]⟩,
  ⟨(1672,1676),[2, 9, 12, 33, 36, 450]⟩,
  ⟨(1688,1693),[269]⟩,
  ⟨(1940,1944),[82, 146, 322, 336, 386, 400]⟩,
  ⟨(2208,2212),[256, 258]⟩,
  ⟨(2224,2229),[3, 6, 13, 15, 41, 44, 257, 260, 293]⟩,
  ⟨(2240,2246),[16]⟩,
  ⟨(2256,2263),[34, 221]⟩,
  ⟨(2508,2514),[66, 80, 130, 144, 320, 384]⟩,
  ⟨(2524,2531),[65, 67, 79, 81, 93, 132, 134, 143, 148, 157, 324, 333, 385, 397]⟩,
  ⟨(2540,2548),[73, 97, 140, 164]⟩,
  ⟨(2760,2765),[37, 39]⟩,
  ⟨(2776,2782),[5, 11, 14, 35, 38, 208, 210, 261, 265, 268, 272, 289, 292]⟩,
  ⟨(2792,2799),[10, 17, 20, 29, 43, 46, 209, 212, 245, 288, 297, 300]⟩,
  ⟨(2808,2816),[45, 448]⟩,
  ⟨(2824,2833),[48, 207]⟩,
  ⟨(3044,3050),[338, 402]⟩,
  ⟨(3060,3067),[70, 83, 84, 103, 117, 131, 145, 150, 167, 181, 321, 326, 340, 342, 351, 357, 387, 388, 401, 403, 415, 421]⟩,
  ⟨(3076,3084),[75, 89, 91, 99, 113, 115, 142, 156, 158, 166, 180, 182, 332, 334, 348, 356, 358, 372, 393, 395, 409, 417, 419, 433]⟩,
  ⟨(3092,3101),[77, 98, 105, 107, 112, 121, 141, 162, 172, 174, 176, 188, 352, 364, 416, 425]⟩,
  ⟨(3312,3318),[7]⟩,
  ⟨(3328,3335),[53, 259, 262, 264]⟩,
  ⟨(3344,3352),[25, 28, 49, 52, 194, 213, 217, 220, 241, 244, 267, 270, 291, 294]⟩,
  ⟨(3360,3369),[24, 57, 60, 195, 198, 231, 240, 249, 252, 449, 452, 461]⟩,
  ⟨(3392,3403),[480]⟩,
  ⟨(3596,3603),[339, 375, 406, 439]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1000120170082022b824f2a1f00901071905d70570000127b00017b7f123300803237804c107150d47057f05d022b0a8e2a1faa4f12337bff3317fffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3612,3620),[71, 78, 85, 92, 102, 116, 135, 139, 149, 153, 163, 177, 325, 329, 350, 353, 374, 389, 396, 411, 420, 435]⟩,
  ⟨(3628,3637),[74, 88, 95, 101, 110, 123, 124, 138, 152, 159, 165, 171, 185, 190, 328, 335, 349, 361, 366, 370, 380, 382, 392, 399, 413, 427, 428, 434, 441, 443]⟩,
  ⟨(3644,3654),[69, 133]⟩,
  ⟨(3676,3688),[109, 173]⟩,
  ⟨(3880,3888),[21]⟩,
  ⟨(3896,3905),[211, 214, 216, 273, 276, 299, 302, 485]⟩,
  ⟨(3912,3922),[199, 203, 206, 219, 222, 227, 230, 243, 246, 263, 281, 284, 305, 308, 457, 460, 481, 484]⟩,
  ⟨(3928,3939),[226, 235, 238, 456, 489, 492]⟩,
  ⟨(3960,3973),[205]⟩,
  ⟨(4148,4156),[343, 347, 371, 407, 414, 438]⟩,
  ⟨(4164,4173),[119, 183, 346, 359, 373, 379, 410, 423, 437, 446]⟩,
  ⟨(4180,4190),[87, 151, 327, 341, 391, 405]⟩,
  ⟨(4212,4224),[127, 191, 367, 381, 431, 445]⟩,
  ⟨(4448,4458),[453]⟩,
  ⟨(4464,4475),[202, 251, 254, 313, 316]⟩,
  ⟨(4480,4492),[215, 277]⟩,
  ⟨(4496,4509),[229]⟩,
  ⟨(4512,4526),[197]⟩,
  ⟨(4544,4560),[237]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1000120170082022b824f2a1f00901071905d70570000127b00017b7f123300803237804c107150d47057f05d022b0a8e2a1faa4f12337bff3317fffe = some 0x1233000133376aee9abbeeefbbbf78fcd2f3fcfdf3f712125a7b12337bff5a7b68ec7bffececd2f378fcf3f7fcfd9abb6aeebbbfeeef12337bff3337fffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1233000133376aee9abbeeefbbbf78fcd2f3fcfdf3f712125a7b12337bff5a7b68ec7bffececd2f378fcf3f7fcfd9abb6aeebbbfeeef12337bff3337fffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2704
