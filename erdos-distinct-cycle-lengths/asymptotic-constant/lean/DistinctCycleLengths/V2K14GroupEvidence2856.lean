module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2856
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 272), (287, 288), (287, 288), (287, 288), (287, 288), (287, 288), (287, 288), (267, 268), (287, 288), (287, 288), (267, 268), (287, 288), (287, 288), (287, 288), (287, 288), (263, 264), (287, 288), (287, 288), (267, 268), (267, 268), (267, 268), (287, 288), (267, 268), (287, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data66.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1108),[464]⟩,
  ⟨(1108,1112),[18, 40]⟩,
  ⟨(1112,1116),[32]⟩,
  ⟨(1415,1420),[1, 4, 64, 128]⟩,
  ⟨(1678,1684),[269, 450]⟩,
  ⟨(1686,1692),[2, 8]⟩,
  ⟨(1945,1952),[322, 336, 386, 400]⟩,
  ⟨(1949,1956),[41, 44, 82, 146]⟩,
  ⟨(1953,1960),[9, 12, 33, 36]⟩,
  ⟨(2212,2220),[258]⟩,
  ⟨(2216,2224),[15, 256]⟩,
  ⟨(2220,2228),[13]⟩,
  ⟨(2252,2260),[293]⟩,
  ⟨(2256,2264),[34, 221]⟩,
  ⟨(2260,2268),[16]⟩,
  ⟨(2296,2304),[68, 129]⟩,
  ⟨(2519,2528),[265, 268, 289, 292, 333, 397]⟩,
  ⟨(2523,2532),[11, 14, 35, 38, 79, 93, 143, 157, 257, 260, 320, 384]⟩,
  ⟨(2527,2536),[3, 6, 66, 80, 130, 144]⟩,
  ⟨(2786,2796),[272, 288]⟩,
  ⟨(2790,2800),[29, 39, 45, 210]⟩,
  ⟨(2794,2804),[37, 208]⟩,
  ⟨(2826,2836),[323, 329, 337, 353, 390, 396, 404, 420]⟩,
  ⟨(2830,2840),[10, 48, 78, 86, 92, 102, 108, 116, 139, 147, 153, 163, 169, 177, 207, 245, 261, 321, 388, 448]⟩,
  ⟨(2834,2844),[70, 76, 84, 100, 131, 137, 145, 161]⟩,
  ⟨(3053,3064),[351, 415]⟩,
  ⟨(3057,3068),[297, 300, 338, 402]⟩,
  ⟨(3061,3072),[43, 46]⟩,
  ⟨(3093,3104),[259, 262, 352, 357, 416, 421]⟩,
  ⟨(3097,3108),[25, 28, 49, 52, 98, 103, 112, 117, 162, 167, 176, 181, 217, 220, 241, 244]⟩,
  ⟨(3101,3112),[17, 20, 77, 141, 209, 212]⟩,
  ⟨(3360,3372),[264, 332, 347, 356, 363, 371, 377, 393, 414, 417, 430, 438, 444, 461]⟩,
  ⟨(3364,3376),[53, 75, 89, 99, 113, 126, 142, 156, 166, 180, 187, 240, 324, 331, 339, 345, 355, 361, 369, 385, 398, 406, 412, 422, 428, 436]⟩,
  ⟨(3368,3380),[7, 67, 81, 94, 110, 118, 124, 134, 148, 155, 171, 179, 185, 194]⟩,
  ⟨(3400,3412),[480]⟩,
  ⟨(3404,3416),[24, 231]⟩,
  ⟨(3408,3420),[213]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10001200510505073d0557257020a0a3b8a0f3a1f000012330001337f00330080323780040a3b0ace3a1fea4f507350dc7257f85d00337bff3317ffde := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3627,3640),[299, 302, 370, 375, 434, 439]⟩,
  ⟨(3631,3644),[267, 270, 291, 294, 335, 349, 399, 413]⟩,
  ⟨(3635,3648),[57, 60, 95, 159, 249, 252]⟩,
  ⟨(3667,3680),[273, 276, 328, 392, 457, 460, 481, 484]⟩,
  ⟨(3671,3684),[74, 88, 109, 138, 152, 173, 203, 206, 211, 214, 227, 230, 325, 389, 449, 452]⟩,
  ⟨(3675,3688),[71, 85, 101, 135, 149, 165, 195, 198]⟩,
  ⟨(3894,3908),[350, 374, 411, 435]⟩,
  ⟨(3898,3912),[342, 364, 379, 403, 425, 446]⟩,
  ⟨(3902,3916),[107, 121, 174, 188]⟩,
  ⟨(3934,3948),[485]⟩,
  ⟨(3938,3952),[216, 226]⟩,
  ⟨(3942,3956),[21]⟩,
  ⟨(3974,3988),[263, 456]⟩,
  ⟨(3982,3996),[199, 205]⟩,
  ⟨(4201,4216),[313, 316, 346, 367, 381, 410, 431, 445]⟩,
  ⟨(4205,4220),[127, 191, 251, 254, 281, 284, 305, 308, 343, 359, 373, 407, 423, 437, 489, 492]⟩,
  ⟨(4209,4224),[119, 183, 219, 222, 235, 238, 243, 246]⟩,
  ⟨(4432,4448),[382, 443]⟩,
  ⟨(4512,4528),[202, 453]⟩,
  ⟨(4548,4564),[277]⟩,
  ⟨(4552,4568),[215, 237]⟩,
  ⟨(4556,4572),[229]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2856
