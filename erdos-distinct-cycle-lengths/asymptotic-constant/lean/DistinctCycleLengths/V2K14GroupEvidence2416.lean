module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis06

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2416
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(292, 301), (296, 297), (276, 269), (296, 297), (296, 297), (276, 269), (296, 297), (296, 297), (296, 297), (296, 297), (276, 269), (296, 297), (296, 297), (296, 297), (292, 301), (276, 269), (296, 297), (296, 297), (292, 301), (292, 301), (296, 297), (296, 297), (296, 297), (296, 297)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data26.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1452,1465),[32]⟩,
  ⟨(1457,1460),[320, 385]⟩,
  ⟨(1476,1489),[8, 24, 66]⟩,
  ⟨(1726,1736),[9, 64]⟩,
  ⟨(1752,1758),[22, 31, 160, 451]⟩,
  ⟨(1768,1790),[16, 36]⟩,
  ⟨(1995,2012),[256, 392]⟩,
  ⟨(2027,2028),[1, 2, 128]⟩,
  ⟨(2044,2059),[4, 20, 48, 84, 184, 356]⟩,
  ⟨(2051,2052),[7]⟩,
  ⟨(2068,2083),[131, 167]⟩,
  ⟨(2296,2304),[384, 448]⟩,
  ⟨(2320,2328),[3, 129, 136, 288, 304, 352, 476]⟩,
  ⟨(2336,2360),[28, 56]⟩,
  ⟨(2344,2352),[6, 40, 258, 294]⟩,
  ⟨(2368,2376),[193]⟩,
  ⟨(2589,2604),[449, 456]⟩,
  ⟨(2620,2621),[11, 17, 38, 65, 72, 75, 289, 296, 407, 414, 452, 480]⟩,
  ⟨(2636,2653),[23, 30, 35, 68, 93, 96, 112, 156, 161, 168, 177]⟩,
  ⟨(2644,2645),[14]⟩,
  ⟨(2652,2685),[60]⟩,
  ⟨(2660,2677),[102]⟩,
  ⟨(2890,2896),[33, 257, 264, 322, 387, 400, 458]⟩,
  ⟨(2912,2922),[10, 25, 39, 67, 80, 100, 152, 276, 313, 324, 340, 355, 368, 469, 504]⟩,
  ⟨(2914,2920),[73, 200, 390]⟩,
  ⟨(2928,2954),[34, 50, 59, 92, 163, 176, 380]⟩,
  ⟨(2936,2946),[12, 15, 69, 70, 76, 86, 97, 104, 132, 135, 151, 169, 487]⟩,
  ⟨(2944,2986),[52]⟩,
  ⟨(2952,2978),[191, 229]⟩,
  ⟨(3159,3172),[416]⟩,
  ⟨(3183,3196),[265]⟩,
  ⟨(3188,3191),[29, 57, 272, 292, 323, 386, 408, 450, 472]⟩,
  ⟨(3204,3223),[18, 27, 164, 290, 312, 348, 354, 370, 376, 379, 468]⟩,
  ⟨(3212,3215),[47, 137, 138, 144, 174, 192, 195, 262, 278, 360, 391, 455, 471]⟩,
  ⟨(3220,3255),[372]⟩,
  ⟨(3228,3247),[42, 94, 121, 149, 159, 225, 318]⟩,
  ⟨(3244,3279),[183]⟩,
  ⟨(3460,3464),[412, 440]⟩,
  ⟨(3480,3492),[21, 49, 484]⟩,
  ⟨(3484,3488),[5, 158, 267, 303, 331, 358, 394, 423, 457, 464]⟩,
  ⟨(3496,3524),[188]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100009111b1079f01000081518105cf1915015d1010081d4301815700510b47000000220000010b9183439bd1a1079b0201015370511b7f1b1785dffbf7dffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3504,3516),[19, 46, 55, 62, 83, 89, 130, 145, 165, 166, 172, 236, 260, 285, 286, 297, 362, 406, 415, 418, 453, 460, 479, 481, 488, 497]⟩,
  ⟨(3508,3512),[399]⟩,
  ⟨(3520,3548),[43, 85, 120, 148, 179, 185, 227, 243, 310]⟩,
  ⟨(3528,3540),[215, 222]⟩,
  ⟨(3544,3572),[126]⟩,
  ⟨(3753,3764),[353, 388, 478]⟩,
  ⟨(3756,3761),[404, 432]⟩,
  ⟨(3772,3793),[308]⟩,
  ⟨(3777,3788),[134]⟩,
  ⟨(3780,3785),[87, 99, 220, 232, 259, 281, 295, 311, 330, 359, 395, 422, 465, 466, 485, 492]⟩,
  ⟨(3796,3817),[53, 91, 101, 108, 124, 190, 228, 284, 305, 306, 363, 419, 435, 442, 477, 496]⟩,
  ⟨(3804,3809),[81, 111, 208, 261, 268, 332, 398, 461, 489]⟩,
  ⟨(3812,3849),[51, 58, 187]⟩,
  ⟨(3820,3841),[77, 105, 133, 140, 171, 197, 213, 235, 241, 511]⟩,
  ⟨(3828,3833),[78, 143, 198]⟩,
  ⟨(3836,3873),[118, 253]⟩,
  ⟨(4046,4064),[454]⟩,
  ⟨(4054,4056),[279, 291, 349, 377, 482]⟩,
  ⟨(4072,4086),[123, 170, 240, 293, 300, 316, 338, 347, 373, 403, 410, 436, 474, 500]⟩,
  ⟨(4078,4080),[79, 142, 196, 273, 367, 430, 494]⟩,
  ⟨(4088,4118),[61, 181, 252, 314, 371, 378]⟩,
  ⟨(4096,4110),[103, 109, 119, 146, 203, 216, 230, 298, 427]⟩,
  ⟨(4102,4104),[270, 463]⟩,
  ⟨(4112,4142),[113, 157, 221, 249, 503]⟩,
  ⟨(4120,4134),[141, 199, 233]⟩,
  ⟨(4128,4174),[245]⟩,
  ⟨(4347,4356),[271, 325, 462]⟩,
  ⟨(4348,4355),[299, 315, 341, 369, 506]⟩,
  ⟨(4364,4387),[115, 178, 317, 381, 444]⟩,
  ⟨(4372,4379),[204, 275, 301, 339, 366, 375, 382, 402, 431, 438, 447, 486]⟩,
  ⟨(4388,4411),[117, 154, 173, 189, 211, 247, 254, 277, 426, 505]⟩,
  ⟨(4396,4403),[238]⟩,
  ⟨(4404,4443),[251]⟩,
  ⟨(4412,4435),[214, 223]⟩,
  ⟨(4420,4427),[207]⟩,
  ⟨(4640,4656),[498]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100009111b1079f01000081518105cf1915015d1010081d4301815700510b47000000220000010b9183439bd1a1079b0201015370511b7f1b1785dffbf7dffe = some 0x879753f7f5b7f7ff9559cccdd5ddcddf7fbfcddf383c1c3d7fd7bfff72fbdb7f7aab5b7af1e999fbfbaf7ffbf5b7f7ff5bebb3fb7afbfb7f7fbfcddffbffdffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4664,4680),[283, 493, 509, 510]⟩,
  ⟨(4680,4712),[434, 443]⟩,
  ⟨(4688,4704),[269]⟩,
  ⟨(4712,4728),[205, 206]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x879753f7f5b7f7ff9559cccdd5ddcddf7fbfcddf383c1c3d7fd7bfff72fbdb7f7aab5b7af1e999fbfbaf7ffbf5b7f7ff5bebb3fb7afbfb7f7fbfcddffbffdffe = some 0xe79773f7f5b7f7ff9d5dcccdd5ddcddf7fbfcddf383c1c3d7fd7bfff7afbfb7f7aab5b7af1e9f9fbfbaf7ffbf5b7f7ff5bebb3fb7afbfb7f7fbfcddffbffdffe := by decide +kernel
theorem ends2 : part2.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0xe79773f7f5b7f7ff9d5dcccdd5ddcddf7fbfcddf383c1c3d7fd7bfff7afbfb7f7aab5b7af1e9f9fbfbaf7ffbf5b7f7ff5bebb3fb7afbfb7f7fbfcddffbffdffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark2
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1,ends2]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1,strict2]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2416
