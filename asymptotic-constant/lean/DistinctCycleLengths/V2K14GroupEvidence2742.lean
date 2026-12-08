module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2742
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(273, 262), (293, 298), (293, 298), (293, 298), (293, 298), (293, 298), (293, 298), (273, 262), (293, 298), (293, 298), (273, 262), (293, 298), (293, 298), (293, 298), (293, 298), (273, 262), (273, 262), (273, 262), (293, 298), (293, 298), (273, 262), (293, 298), (273, 262), (293, 298)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data65.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1132),[114, 128, 136, 320]⟩,
  ⟨(1445,1454),[1, 4]⟩,
  ⟨(1716,1718),[8, 15, 18, 34, 80, 96, 256, 272, 288, 306]⟩,
  ⟨(1978,1991),[9, 12, 129, 132, 137, 140]⟩,
  ⟨(2240,2264),[2, 13, 258, 269, 338, 354]⟩,
  ⟨(2304,2312),[16, 29, 32, 45, 64, 125, 135, 384]⟩,
  ⟨(2574,2577),[3, 6, 11, 14, 131, 134, 257, 260, 265, 268, 385, 388]⟩,
  ⟨(2617,2646),[17, 22, 25, 35, 36, 44, 81, 100, 145, 164, 273, 292]⟩,
  ⟨(2836,2850),[66, 77, 82, 95, 98, 111, 112, 130, 133, 141, 274, 287, 290, 303, 336, 349, 352, 365, 368, 389]⟩,
  ⟨(2890,2908),[7, 48, 50, 144, 149, 160, 165, 192, 245, 264, 317]⟩,
  ⟨(3098,3123),[139, 142, 393, 396]⟩,
  ⟨(3163,3170),[20, 28, 30, 33, 41, 43, 65, 68, 73, 76, 86, 89, 94, 99, 107, 108, 113, 116, 121, 124, 148, 150, 153, 158, 161, 163, 171, 172, 193, 196, 209, 214, 217, 227, 228, 236, 241, 244, 259, 262, 278, 281, 286, 291, 299, 300, 337, 342, 345, 355, 356, 364, 401, 406, 409, 419, 420, 428, 465, 484]⟩,
  ⟨(3432,3436),[10, 31, 47, 63, 93, 109, 197, 210, 215, 226, 231, 240, 261, 285, 301, 304, 402, 407, 418, 423, 464, 469, 480, 485]⟩,
  ⟨(3476,3504),[21, 24, 37, 40, 72, 117, 178, 437]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x31002300000020109c02c612330001301d224700012005b81de247337f0033109c02c600330004183b42737bff3237b81de24733178005bb3ff377ffde := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3694,3709),[83, 91, 102, 110, 156, 169, 201, 204, 211, 222, 230, 235, 249, 252, 267, 270, 275, 283, 294, 302, 340, 348, 350, 353, 361, 363, 387, 390, 395, 398, 403, 414, 422, 427, 468, 470, 473, 478, 481, 483, 491, 492]⟩,
  ⟨(3749,3766),[51, 54, 59, 62, 67, 70, 179, 182, 305, 308, 313, 316, 369, 372, 433, 436]⟩,
  ⟨(3789,3838),[49, 52]⟩,
  ⟨(3956,3982),[351, 367]⟩,
  ⟨(4022,4028),[69, 87, 90, 103, 106, 120, 151, 159, 167, 175, 183, 213, 221, 229, 237, 279, 282, 295, 298, 341, 344, 357, 360, 405, 413, 421, 429, 432]⟩,
  ⟨(4062,4100),[58, 61, 263, 309]⟩,
  ⟨(4218,4255),[219, 238, 411, 430, 476, 489]⟩,
  ⟨(4290,4295),[75, 78, 187, 190, 195, 198, 203, 206, 377, 380, 441, 444, 497, 500, 505, 508]⟩,
  ⟨(4335,4362),[57, 60, 177, 180, 185, 188]⟩,
  ⟨(4552,4568),[471, 479, 487, 495]⟩,
  ⟨(4608,4624),[55, 312]⟩,
  ⟨(4648,4696),[71, 181, 189, 373]⟩,
  ⟨(4688,4768),[53]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x31002300000020109c02c612330001301d224700012005b81de247337f0033109c02c600330004183b42737bff3237b81de24733178005bb3ff377ffde = some 0x12129abbd2f30000123378fc6aee5a7b1233bb3ff37700013337fcddeecf7bff123378fc6aee5a7b7afe9abbd2f37bff3337fcddeecf7bfffeffbb3ff377ffde := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x12129abbd2f30000123378fc6aee5a7b1233bb3ff37700013337fcddeecf7bff123378fc6aee5a7b7afe9abbd2f37bff3337fcddeecf7bfffeffbb3ff377ffde
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2742
