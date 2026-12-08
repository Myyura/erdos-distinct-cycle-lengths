module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2300
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 272), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (272, 272), (280, 281), (280, 281), (272, 272), (280, 281), (280, 281), (280, 281), (280, 281), (272, 272), (280, 281), (280, 281), (272, 272), (272, 272), (272, 272), (280, 281), (272, 272), (280, 281)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data67.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1106),[18, 32, 40, 464]⟩,
  ⟨(1392,1396),[64, 128]⟩,
  ⟨(1664,1668),[1, 2, 4, 8, 9, 12, 33, 36, 269, 450]⟩,
  ⟨(1936,1940),[82, 146, 322, 336, 386, 400]⟩,
  ⟨(2208,2212),[13, 15, 41, 44, 256, 258]⟩,
  ⟨(2224,2230),[3, 6, 16, 34, 221, 257, 260, 293]⟩,
  ⟨(2496,2502),[66, 79, 80, 93, 130, 143, 144, 157, 320, 333, 384, 397]⟩,
  ⟨(2512,2520),[68, 70, 76, 84, 100, 129, 131, 137, 145, 161, 321, 388]⟩,
  ⟨(2768,2774),[11, 14, 29, 35, 37, 38, 39, 43, 45, 46, 208, 210, 265, 268, 272, 288, 289, 292, 297, 300]⟩,
  ⟨(2784,2792),[5, 10, 17, 20, 48, 207, 209, 212, 245, 261, 448]⟩,
  ⟨(3040,3046),[338, 351, 402, 415]⟩,
  ⟨(3056,3064),[67, 77, 78, 81, 86, 92, 94, 98, 102, 103, 108, 110, 112, 116, 117, 118, 124, 134, 139, 141, 147, 148, 153, 155, 162, 163, 167, 169, 171, 176, 177, 179, 181, 185, 323, 324, 329, 331, 337, 339, 345, 352, 353, 355, 357, 361, 369, 385, 390, 396, 398, 404, 406, 412, 416, 420, 421, 422, 428, 436]⟩,
  ⟨(3328,3336),[7, 25, 28, 49, 52, 53, 57, 60, 194, 217, 220, 240, 241, 244, 249, 252, 259, 262, 264, 267, 270, 291, 294, 461]⟩,
  ⟨(3344,3354),[24, 195, 198, 213, 231, 449, 452, 480]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10001201700101071905570570002022b820f2a1f0000127b00017b7f123300803237804c022b0a8e2a1faa4f107150d47057f05d12337bff3317fffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3600,3608),[75, 89, 95, 99, 107, 113, 121, 126, 142, 156, 159, 166, 174, 180, 187, 188, 332, 335, 342, 347, 349, 356, 363, 364, 370, 371, 375, 377, 379, 393, 399, 403, 413, 414, 417, 425, 430, 434, 438, 439, 444, 446]⟩,
  ⟨(3616,3626),[71, 74, 85, 88, 101, 109, 135, 138, 149, 152, 165, 173, 325, 328, 389, 392]⟩,
  ⟨(3632,3644),[69, 133]⟩,
  ⟨(3872,3880),[299, 302]⟩,
  ⟨(3888,3898),[21, 203, 206, 211, 214, 216, 219, 222, 226, 227, 230, 235, 238, 243, 246, 273, 276, 281, 284, 305, 308, 457, 460, 481, 484, 485, 489, 492]⟩,
  ⟨(3904,3916),[199, 205, 263, 456]⟩,
  ⟨(4144,4152),[350, 374, 382, 411, 435, 443]⟩,
  ⟨(4160,4170),[119, 127, 183, 191, 343, 346, 359, 367, 373, 381, 407, 410, 423, 431, 437, 445]⟩,
  ⟨(4176,4188),[87, 151, 327, 341, 391, 405]⟩,
  ⟨(4432,4442),[251, 254, 313, 316]⟩,
  ⟨(4448,4460),[202, 453]⟩,
  ⟨(4464,4478),[215, 229, 237, 277]⟩,
  ⟨(4480,4496),[197]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x10001201700101071905570570002022b820f2a1f0000127b00017b7f123300803237804c022b0a8e2a1faa4f107150d47057f05d12337bff3317fffe = some 0x12330001333778fcd2f3fcfdf3f76aee9abbeeefbbbf12125a7b12337bff5a7b68ec7bffecec9abb6aeebbbfeeefd2f378fcf3f7fcfd12337bff3337fffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x12330001333778fcd2f3fcfdf3f76aee9abbeeefbbbf12125a7b12337bff5a7b68ec7bffecec9abb6aeebbbfeeefd2f378fcf3f7fcfd12337bff3337fffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2300
