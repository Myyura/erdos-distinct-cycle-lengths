module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2664
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 272), (295, 296), (247, 248), (271, 272), (295, 296), (271, 272), (295, 296), (271, 272), (271, 272), (295, 296), (295, 272), (271, 272), (271, 272), (295, 296), (295, 272), (271, 272), (271, 272), (295, 296), (271, 296), (271, 272), (271, 272), (271, 272), (271, 272), (271, 272)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data55.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1112),[416]⟩,
  ⟨(1108,1136),[32]⟩,
  ⟨(1112,1156),[64]⟩,
  ⟨(1132,1136),[1, 2, 8]⟩,
  ⟨(1626,1632),[15, 16]⟩,
  ⟨(1632,1650),[256]⟩,
  ⟨(1656,1674),[384]⟩,
  ⟨(1674,1680),[3, 9, 212, 480]⟩,
  ⟨(2144,2176),[48]⟩,
  ⟨(2176,2192),[264]⟩,
  ⟨(2192,2224),[224]⟩,
  ⟨(2200,2216),[160, 320]⟩,
  ⟨(2200,2240),[79, 128, 148]⟩,
  ⟨(2216,2224),[4, 6, 7, 11, 12, 13, 14, 17, 18, 19, 20, 24, 25, 27, 192, 214, 288, 308]⟩,
  ⟨(2224,2240),[276, 448]⟩,
  ⟨(2240,2248),[372]⟩,
  ⟨(2240,2272),[244]⟩,
  ⟨(2248,2264),[340]⟩,
  ⟨(2696,2710),[400]⟩,
  ⟨(2720,2734),[260, 262, 263, 265, 271]⟩,
  ⟨(2734,2768),[49, 50, 51, 52, 56, 57, 59, 228, 230, 231, 232, 239]⟩,
  ⟨(2744,2758),[168, 324, 326, 327, 328, 335]⟩,
  ⟨(2744,2782),[136, 144, 150, 152, 153, 155]⟩,
  ⟨(2758,2768),[22, 28, 196, 198, 199, 200, 207, 208, 215, 216, 217, 219, 296, 304, 310, 312, 313, 315, 495]⟩,
  ⟨(2768,2782),[272, 278, 280, 281, 283]⟩,
  ⟨(2782,2792),[352, 374]⟩,
  ⟨(2782,2816),[246]⟩,
  ⟨(2792,2806),[180, 342]⟩,
  ⟨(2792,2830),[68, 70, 71, 76, 77, 78, 84]⟩,
  ⟨(2806,2816),[5, 26]⟩,
  ⟨(3264,3276),[267, 464]⟩,
  ⟨(3276,3312),[54, 60, 233]⟩,
  ⟨(3288,3300),[164, 166, 167, 169, 175, 329, 401, 402, 403, 404, 408, 409, 411]⟩,
  ⟨(3288,3324),[132, 134, 135, 137, 143, 151]⟩,
  ⟨(3300,3312),[23, 29, 30, 201, 223, 292, 294, 295, 297, 303, 311]⟩,
  ⟨(3312,3324),[261, 268, 269, 270, 279, 463]⟩,
  ⟨(3324,3336),[356, 358, 359, 360, 367, 368, 375, 376, 377, 379]⟩,
  ⟨(3324,3360),[58, 229, 236, 237, 238, 240, 247, 248, 249, 251]⟩,
  ⟨(3336,3348),[116, 176, 182, 184, 185, 187, 325, 332, 333, 334, 336, 343, 344, 345, 347]⟩,
  ⟨(3336,3372),[86, 92, 145, 146, 147, 154]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x800100018001000000010b1f00010bd181d10bd1f3f10bd183d10bd1fbf10bd1f3f18bd183d10b5183d10fdf83d1001000001050f0d11f5f00017fdffbfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3348,3360),[197, 204, 205, 206, 209, 210, 211, 218, 305, 306, 307, 314, 484, 486, 487, 492, 493, 494, 500]⟩,
  ⟨(3360,3372),[273, 274, 275, 282]⟩,
  ⟨(3384,3420),[69]⟩,
  ⟨(3818,3856),[55, 61, 62, 235]⟩,
  ⟨(3832,3842),[171, 331, 406, 412]⟩,
  ⟨(3832,3866),[139, 159]⟩,
  ⟨(3842,3856),[203, 299, 319]⟩,
  ⟨(3856,3866),[287, 465, 466, 467, 472, 473, 475]⟩,
  ⟨(3866,3880),[361, 383]⟩,
  ⟨(3866,3904),[255]⟩,
  ⟨(3880,3890),[118, 124, 165, 172, 173, 174, 183, 351, 410]⟩,
  ⟨(3880,3914),[87, 93, 94, 133, 140, 141, 142]⟩,
  ⟨(3890,3904),[293, 300, 301, 302, 502, 508]⟩,
  ⟨(3904,3914),[452, 454, 455, 460, 461, 462]⟩,
  ⟨(3914,3928),[357, 364, 365, 366, 369, 370, 371, 378]⟩,
  ⟨(3914,3952),[241, 242, 243, 250]⟩,
  ⟨(3928,3938),[177, 178, 179, 186, 337, 338, 339, 346]⟩,
  ⟨(3938,3952),[485]⟩,
  ⟨(4352,4360),[479]⟩,
  ⟨(4376,4384),[407, 413, 414]⟩,
  ⟨(4408,4424),[363]⟩,
  ⟨(4424,4432),[119, 125, 126, 191]⟩,
  ⟨(4432,4448),[503, 509, 510]⟩,
  ⟨(4448,4456),[474]⟩,
  ⟨(4496,4504),[453]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x800100018001000000010b1f00010bd181d10bd1f3f10bd183d10bd1fbf10bd1f3f18bd183d10b5183d10fdf83d1001000001050f0d11f5f00017fdffbfe = some 0x70d0f0f18f0ff0f1000000017fdf00018fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf170d0000070d0f0f17fdf00017fdffbfe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x70d0f0f18f0ff0f1000000017fdf00018fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf18fdffbf170d0000070d0f0f17fdf00017fdffbfe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2664
