module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2204
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 276), (286, 288), (286, 288), (286, 288), (286, 288), (286, 288), (286, 288), (277, 276), (286, 288), (286, 288), (277, 276), (286, 288), (286, 288), (286, 288), (286, 288), (277, 276), (286, 288), (286, 288), (277, 276), (277, 276), (277, 276), (286, 288), (277, 276), (286, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data66.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1126,1128),[18, 32, 40, 464]⟩,
  ⟨(1421,1428),[1, 4, 64, 128]⟩,
  ⟨(1698,1704),[2, 8, 269, 450]⟩,
  ⟨(1975,1980),[9, 12, 33, 36, 41, 44, 82, 146, 322, 336, 386, 400]⟩,
  ⟨(2252,2256),[13, 15, 256, 258]⟩,
  ⟨(2270,2280),[16, 34, 221, 293]⟩,
  ⟨(2288,2304),[68, 129]⟩,
  ⟨(2547,2556),[3, 6, 11, 14, 35, 38, 66, 79, 80, 93, 130, 143, 144, 157, 257, 260, 265, 268, 289, 292, 320, 333, 384, 397]⟩,
  ⟨(2824,2832),[29, 37, 39, 45, 208, 210, 272, 288]⟩,
  ⟨(2842,2856),[10, 48, 70, 76, 78, 84, 86, 92, 100, 102, 108, 116, 131, 137, 139, 145, 147, 153, 161, 163, 169, 177, 207, 245, 261, 321, 323, 329, 337, 353, 388, 390, 396, 404, 420, 448]⟩,
  ⟨(3101,3108),[43, 46, 297, 300, 338, 351, 402, 415]⟩,
  ⟨(3119,3132),[17, 20, 25, 28, 49, 52, 77, 98, 103, 112, 117, 141, 162, 167, 176, 181, 209, 212, 217, 220, 241, 244, 259, 262, 352, 357, 416, 421]⟩,
  ⟨(3396,3408),[7, 53, 67, 75, 81, 89, 94, 99, 110, 113, 118, 124, 126, 134, 142, 148, 155, 156, 166, 171, 179, 180, 185, 187, 194, 240, 264, 324, 331, 332, 339, 345, 347, 355, 356, 361, 363, 369, 371, 377, 385, 393, 398, 406, 412, 414, 417, 422, 428, 430, 436, 438, 444, 461]⟩,
  ⟨(3414,3432),[24, 213, 231, 480]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10001200510505073d0557257020a0a3b8a0f3a1f000012330001337f00330080323780040a3b0ace3a1fea4f507350dc7257f85d00337bff3317ffde := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3673,3684),[57, 60, 95, 159, 249, 252, 267, 270, 291, 294, 299, 302, 335, 349, 370, 375, 399, 413, 434, 439]⟩,
  ⟨(3691,3708),[71, 74, 85, 88, 101, 109, 135, 138, 149, 152, 165, 173, 195, 198, 203, 206, 211, 214, 227, 230, 273, 276, 325, 328, 389, 392, 449, 452, 457, 460, 481, 484]⟩,
  ⟨(3950,3960),[107, 121, 174, 188, 342, 350, 364, 374, 379, 403, 411, 425, 435, 446]⟩,
  ⟨(3968,3984),[21, 216, 226, 485]⟩,
  ⟨(3986,4008),[199, 205, 263, 456]⟩,
  ⟨(4245,4260),[119, 127, 183, 191, 219, 222, 235, 238, 243, 246, 251, 254, 281, 284, 305, 308, 313, 316, 343, 346, 359, 367, 373, 381, 407, 410, 423, 431, 437, 445, 489, 492]⟩,
  ⟨(4504,4512),[382, 443]⟩,
  ⟨(4540,4560),[202, 453]⟩,
  ⟨(4558,4584),[215, 229, 237, 277]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x10001200510505073d0557257020a0a3b8a0f3a1f000012330001337f00330080323780040a3b0ace3a1fea4f507350dc7257f85d00337bff3317ffde = some 0x12330001333778fcd2f3fcddf3776aee9abbeecfbb3f12125a7b12337bff5a7b68ec7bffeccc9abb6aeebb3feecfd2f378fcf377fcdd12337bff3337ffde := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x12330001333778fcd2f3fcddf3776aee9abbeecfbb3f12125a7b12337bff5a7b68ec7bffeccc9abb6aeebb3feecfd2f378fcf377fcdd12337bff3337ffde
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2204
