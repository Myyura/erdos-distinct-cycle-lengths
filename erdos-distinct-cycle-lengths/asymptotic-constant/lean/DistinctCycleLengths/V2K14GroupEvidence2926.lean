module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2926
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(268, 268), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (268, 268), (285, 286), (285, 286), (285, 286), (268, 268), (285, 286), (285, 286), (268, 268), (285, 286), (268, 268), (285, 286), (268, 268), (268, 268), (285, 286), (268, 268), (285, 286), (285, 286), (285, 286)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data64.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1106,1108),[48, 64, 72, 416]⟩,
  ⟨(1408,1412),[1, 4, 18, 128]⟩,
  ⟨(1676,1680),[8, 400]⟩,
  ⟨(1944,1948),[2, 9, 12, 15, 34, 65, 68, 73, 76, 176, 256, 269, 272, 288, 386, 434]⟩,
  ⟨(2212,2216),[13, 258]⟩,
  ⟨(2246,2252),[3, 11, 16, 32, 67, 143, 191, 260, 268, 287, 324, 384]⟩,
  ⟨(2280,2288),[19, 132]⟩,
  ⟨(2514,2520),[50, 63, 66, 71, 160, 173, 320, 325]⟩,
  ⟨(2782,2788),[6, 14, 29, 45, 69, 70, 75, 77, 130, 162, 178, 257, 265, 274, 303, 306, 321, 332, 397, 432]⟩,
  ⟨(2816,2824),[27, 35, 51, 59, 80, 83, 91, 96, 115, 140, 164, 172, 180, 196, 199, 204, 228, 247, 276, 292, 343, 387, 435, 448]⟩,
  ⟨(3084,3092),[7, 10, 17, 20, 25, 28, 31, 33, 36, 41, 44, 81, 84, 97, 100, 114, 119, 131, 134, 139, 141, 142, 144, 157, 179, 182, 187, 190, 195, 198, 224, 229, 243, 246, 259, 261, 262, 264, 275, 278, 283, 286, 339, 342, 385, 388, 393, 396, 402, 415, 449, 452]⟩,
  ⟨(3318,3324),[78, 290, 329, 445]⟩,
  ⟨(3352,3360),[43, 54, 62, 85, 99, 101, 107, 118, 123, 161, 169, 188, 194, 225, 236, 242, 244, 252, 271, 284, 300, 338, 340, 348, 356, 359, 364, 395, 443, 451, 453, 459, 496, 499, 507]⟩,
  ⟨(3386,3396),[24, 40, 135, 148, 156, 183, 212, 279, 392, 403, 411, 467]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x80900000008083b280d0001880d3b1f0000109010dc123300049015d8ddb37f10dc1033001010dcd8dd32173011f8dd08cc083b083b7bffc84d3b1fbb1fffde := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3620,3628),[47, 89, 92, 105, 108, 189, 203, 206, 251, 254, 267, 270, 285, 291, 294, 299, 301, 302, 323, 326, 331, 334, 347, 350, 355, 358, 399, 433, 436, 441, 444, 447, 457, 460, 497, 500]⟩,
  ⟨(3654,3664),[55, 58, 87, 95, 163, 165, 166, 168, 197, 205, 208, 213, 307, 310, 466, 471]⟩,
  ⟨(3888,3896),[126, 233, 354, 501]⟩,
  ⟨(3922,3932),[21, 37, 138, 145, 153, 175, 186, 209, 220, 282, 295, 319, 327, 335, 389, 406, 414, 440, 470, 475]⟩,
  ⟨(3956,3968),[159, 263]⟩,
  ⟨(4156,4164),[363, 366, 505, 508]⟩,
  ⟨(4190,4200),[103, 111, 171, 174, 227, 230, 235, 238, 245, 253, 315, 318, 341, 349, 357, 365, 371, 374, 379, 382, 455, 463, 503, 511]⟩,
  ⟨(4224,4236),[149, 152, 407, 410]⟩,
  ⟨(4458,4468),[217, 298, 437, 478]⟩,
  ⟨(4492,4504),[231, 239, 375, 383]⟩,
  ⟨(4526,4540),[167, 215, 223, 311]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x80900000008083b280d0001880d3b1f0000109010dc123300049015d8ddb37f10dc1033001010dcd8dd32173011f8dd08cc083b083b7bffc84d3b1fbb1fffde = some 0x9abb000048cc9abbbb3f0001cccdbb3fc8c878fc78fcdafbc8ccfcddfcddfbff78fcdafb92b378fcfcddfbffb333fcdd48cc9abb9abb7bffcccdbb3fbb3fffde := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x9abb000048cc9abbbb3f0001cccdbb3fc8c878fc78fcdafbc8ccfcddfcddfbff78fcdafb92b378fcfcddfbffb333fcdd48cc9abb9abb7bffcccdbb3fbb3fffde
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2926
