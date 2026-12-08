module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2714
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(318, 313), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (264, 267), (318, 313), (318, 313), (318, 313), (318, 313), (264, 267), (264, 267), (264, 267), (318, 313), (318, 313), (318, 313)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data78.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1160,1164),[1, 3, 6, 80, 256, 384]⟩,
  ⟨(1427,1428),[44, 124, 144, 192]⟩,
  ⟨(1692,1694),[2, 5, 128, 257]⟩,
  ⟨(1956,1961),[42, 122, 272, 320]⟩,
  ⟨(2166,2182),[8, 96]⟩,
  ⟨(2220,2228),[4, 129, 188, 258]⟩,
  ⟨(2320,2328),[236]⟩,
  ⟨(2430,2449),[24, 25, 26, 28, 32, 33, 34, 36, 152, 160, 280, 288]⟩,
  ⟨(2484,2495),[16, 41, 64, 121]⟩,
  ⟨(2694,2716),[48, 88]⟩,
  ⟨(2748,2762),[130, 186, 260, 316]⟩,
  ⟨(2802,2808),[9, 10, 11, 12, 13, 14, 97, 98, 99, 100, 101, 102, 136, 137, 138, 140, 224, 225, 226, 228, 264, 265, 266, 268, 352, 353, 354, 356, 392, 480]⟩,
  ⟨(2854,2856),[234, 364]⟩,
  ⟨(3012,3029),[17, 40, 65, 120]⟩,
  ⟨(3066,3075),[27, 29, 30, 31, 35, 37, 38, 39, 72, 73, 74, 76, 112, 113, 114, 116, 153, 154, 155, 156, 157, 158, 161, 162, 163, 164, 165, 166, 200, 240, 281, 282, 283, 284, 285, 286, 289, 290, 291, 292, 293, 294, 328, 368, 408, 409, 410, 412, 416, 417, 418, 420]⟩,
  ⟨(3276,3296),[60, 132, 185, 314]⟩,
  ⟨(3330,3342),[49, 50, 51, 52, 53, 54, 89, 90, 91, 92, 93, 94, 176, 177, 178, 180, 216, 217, 218, 220, 304, 305, 306, 308, 344, 345, 346, 348, 432, 472]⟩,
  ⟨(3384,3388),[108, 233, 362]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x101000000000100171700010100011417170001011417007f7f01171700011617170001011617007f7f0117171717107f7f011703107f17ffff037f7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3434,3438),[15, 103, 139, 141, 142, 143, 227, 229, 230, 231, 267, 269, 270, 271, 355, 357, 358, 359, 393, 394, 395, 396, 397, 398, 481, 482, 483, 484, 485, 486]⟩,
  ⟨(3540,3563),[18, 66, 296, 376]⟩,
  ⟨(3701,3702),[75, 77, 78, 79, 115, 117, 118, 119, 159, 167, 201, 202, 203, 204, 205, 206, 241, 242, 243, 244, 245, 246, 287, 295, 329, 330, 331, 332, 333, 334, 369, 370, 371, 372, 373, 374, 411, 413, 414, 415, 419, 421, 422, 423, 456, 457, 458, 460, 496, 497, 498, 500]⟩,
  ⟨(3804,3830),[58, 61, 184, 313]⟩,
  ⟨(3912,3922),[106, 109, 232, 361]⟩,
  ⟨(3966,3968),[55, 95, 179, 181, 182, 183, 219, 221, 222, 223, 307, 309, 310, 311, 347, 349, 350, 351, 433, 434, 435, 436, 437, 438, 473, 474, 475, 476, 477, 478]⟩,
  ⟨(4060,4074),[399, 487]⟩,
  ⟨(4068,4097),[20, 68, 168, 248]⟩,
  ⟨(4224,4272),[56]⟩,
  ⟨(4327,4338),[207, 247, 335, 375, 459, 461, 462, 463, 499, 501, 502, 503]⟩,
  ⟨(4332,4364),[57, 59, 62, 312, 440]⟩,
  ⟨(4440,4456),[105, 107, 110, 360, 488]⟩,
  ⟨(4594,4602),[439, 479]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x101000000000100171700010100011417170001011417007f7f01171700011617170001011617007f7f0117171717107f7f011703107f17ffff037f7e = some 0xff01ffff00ff0001ff00ffff00ff0101ff17ffff00ff0117ff01ffff01ff1701ff17ffff00ff0117ff01ffff01ff1717ff7effff01ff177fff17ffff17ff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xff01ffff00ff0001ff00ffff00ff0101ff17ffff00ff0117ff01ffff01ff1701ff17ffff00ff0117ff01ffff01ff1717ff7effff01ff177fff17ffff17ff7e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2714
