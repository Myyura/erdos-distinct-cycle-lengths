module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis27

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2657
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 299), (298, 299), (308, 289), (298, 299), (298, 299), (298, 299), (298, 299), (274, 275), (308, 289), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (298, 299), (322, 323), (298, 299)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data111.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1760,1774),[64]⟩,
  ⟨(1774,1808),[1]⟩,
  ⟨(1784,1798),[226]⟩,
  ⟨(1788,1794),[16, 28, 160, 196, 580, 640, 768, 796]⟩,
  ⟨(1798,1832),[2]⟩,
  ⟨(1812,1818),[19]⟩,
  ⟨(2059,2072),[4, 8, 24, 25, 192, 321, 773]⟩,
  ⟨(2073,2106),[257]⟩,
  ⟨(2083,2096),[10]⟩,
  ⟨(2086,2093),[32, 44, 48, 72, 128, 232, 256, 272, 512, 524]⟩,
  ⟨(2097,2130),[34]⟩,
  ⟨(2110,2117),[35, 259, 419, 803]⟩,
  ⟨(2358,2370),[224, 516]⟩,
  ⟨(2372,2404),[17, 769]⟩,
  ⟨(2382,2394),[38, 66]⟩,
  ⟨(2384,2392),[12, 216, 344, 384, 544]⟩,
  ⟨(2396,2428),[18, 162]⟩,
  ⟨(2408,2416),[3, 783]⟩,
  ⟨(2657,2668),[5, 193, 320, 576, 772, 961]⟩,
  ⟨(2682,2691),[68, 88, 140, 144, 432, 528, 540, 684, 816]⟩,
  ⟨(2706,2715),[63, 251, 999]⟩,
  ⟨(2956,2966),[36, 40, 65, 80, 81, 132, 240, 241, 265, 280, 704]⟩,
  ⟨(2970,3000),[29, 385, 781, 797]⟩,
  ⟨(2980,2990),[58, 100, 176, 200, 227, 288, 324, 412, 518, 600, 610, 668, 678, 740, 780, 784, 964, 984]⟩,
  ⟨(2994,3024),[14, 546]⟩,
  ⟨(3004,3014),[15, 163, 179, 291, 331, 771, 787]⟩,
  ⟨(3255,3264),[9, 20, 96, 168, 204, 208, 220, 221, 336, 389, 481, 577, 588, 604, 605, 644, 788, 792, 793, 960]⟩,
  ⟨(3269,3298),[33, 49, 89, 129, 273, 417, 513, 541, 801, 837, 897]⟩,
  ⟨(3278,3289),[60, 84, 156, 228, 244, 248, 268, 284, 416, 616, 672, 688, 708, 712, 800, 812, 836, 852, 896, 912, 1012]⟩,
  ⟨(3279,3288),[6, 11, 22, 26, 27, 98, 170, 194, 206, 210, 323, 338, 483, 590, 775, 790]⟩,
  ⟨(3293,3322),[46, 50, 62, 74, 130, 230, 234, 250, 258, 274, 418, 514, 526, 674, 802]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10008001000013000000000001000300000000001000300001100f3359b0bb00000010000001110001104510000011000001043100501300000005300150570000000a000000000001000f10000023000000000105081b000000091107120f0d13055d310551170009050d100110170000001503130517d407515f3f5fdf7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3302,3313),[51, 91, 131, 231, 275, 359, 515, 543, 675, 703, 831, 839, 899]⟩,
  ⟨(3554,3562),[41, 52, 53, 56, 76, 136, 152, 225, 236, 260, 261, 264, 281, 425, 448, 449, 517, 520, 532, 533, 536, 608, 676, 809, 833, 845, 1005]⟩,
  ⟨(3568,3596),[13, 177, 217, 289, 325, 329, 345, 785, 965]⟩,
  ⟨(3576,3588),[104, 120, 172, 304, 316, 328, 400, 504, 556, 560, 572, 584, 652]⟩,
  ⟨(3578,3586),[39, 42, 59, 67, 82, 134, 243, 267, 282, 354, 355, 442, 706, 806, 807, 826, 995]⟩,
  ⟨(3592,3620),[102, 178, 202, 290, 742, 782, 786]⟩,
  ⟨(3600,3612),[31, 203, 303, 307, 387, 399, 403, 491, 547, 563, 799, 931, 943, 971]⟩,
  ⟨(3853,3860),[21, 97, 209, 293, 348, 388, 408, 409, 480, 496, 548, 552, 592, 645, 736, 748, 777, 865, 976, 989]⟩,
  ⟨(3867,3894),[61, 69, 145, 157, 249, 269, 433, 529, 813, 817, 997]⟩,
  ⟨(3874,3887),[360, 372, 428, 456, 472, 700, 724, 728, 856, 908, 996]⟩,
  ⟨(3877,3884),[7, 110, 114, 166, 186, 187, 195, 295, 322, 339, 550, 554, 578, 594, 774, 779, 791, 935, 963, 978]⟩,
  ⟨(3891,3918),[70, 90, 142, 146, 434, 530, 542, 686, 702, 818, 998]⟩,
  ⟨(3898,3911),[47, 71, 75, 159, 235, 271, 379, 527, 635, 815, 1019]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x10008001000013000000000001000300000000001000300001100f3359b0bb00000010000001110001104510000011000001043100501300000005300150570000000a000000000001000f10000023000000000105081b000000091107120f0d13055d310551170009050d100110170000001503130517d407515f3f5fdf7e = some 0x81020f82105083b000080880001100b00000002011020b28407b2cfb3dffafb0000105101100115d001505d1000103108000105310551171009155df137d17f0101080b010001030407120f1309803b0810018c130d0b3f100980af170fbb3f0f1b1ddf33075d1f0c0f154db107515f010441570f171dfffd3fd7dfbf7ffffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4152,4158),[37, 77, 93, 133, 137, 148, 149, 237, 277, 352, 368, 424, 440, 461, 465, 476, 521, 620, 624, 625, 680, 692, 693, 705, 720, 721, 732, 804, 808, 820, 824, 844, 848, 849, 861, 900, 905, 920, 993, 1004, 1008, 1009]⟩,
  ⟨(4166,4192),[201, 397, 401, 413, 561, 601, 669, 941, 969, 985]⟩,
  ⟨(4172,4186),[116, 340, 396, 484, 756, 760, 868, 888, 940, 944, 968, 980]⟩,
  ⟨(4176,4182),[55, 78, 154, 255, 262, 382, 422, 450, 519, 534, 538, 611, 638, 679, 698, 835, 1007, 1023]⟩,
  ⟨(4190,4216),[122, 174, 318, 330, 402, 506, 562, 574, 586, 654]⟩,
  ⟨(4196,4210),[103, 119, 123, 175, 191, 219, 319, 327, 343, 347, 487, 507, 575, 587, 655, 743, 759, 871, 947, 959, 967, 983]⟩,
  ⟨(4451,4456),[113, 124, 125, 169, 180, 205, 292, 296, 297, 308, 312, 313, 332, 393, 404, 497, 549, 589, 593, 660, 737, 752, 764, 765, 864, 948, 972, 973]⟩,
  ⟨(4465,4490),[85, 229, 245, 357, 361, 429, 457, 673, 689, 701, 709, 729, 829, 853, 857, 909, 913, 925, 1013]⟩,
  ⟨(4470,4485),[356, 444, 632, 1016]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x81020f82105083b000080880001100b00000002011020b28407b2cfb3dffafb0000105101100115d001505d1000103108000105310551171009155df137d17f0101080b010001030407120f1309803b0810018c130d0b3f100980af170fbb3f0f1b1ddf33075d1f0c0f154db107515f010441570f171dfffd3fd7dfbf7ffffe = some 0x8933b0fa23953bbb8019b0882103321b01000093233330baa517b3dfb3dffafb319110d313130137f43351df3010d0314903110d33077d17d00f157df577d3ff0d03089b110223071507334f331fb23b481103bd1b9d1fbfd31983bf172fbb7f8f3b3dff3b077f1f8c1fd74db537537f3d9641d72f377dfffdbfd7ffbf7ffffe := by decide +kernel
theorem ends2 : part2.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part3 : List BandGroup := [
  ⟨(4475,4480),[115, 126, 167, 171, 182, 207, 222, 223, 298, 299, 314, 315, 334, 335, 391, 395, 406, 499, 566, 570, 571, 579, 591, 606, 607, 646, 662, 739, 767, 794, 795, 866, 882, 934, 950, 962, 974, 979]⟩,
  ⟨(4489,4514),[86, 158, 246, 270, 286, 358, 446, 618, 634, 690, 710, 714, 814, 838, 854, 898, 914, 1014, 1018]⟩,
  ⟨(4494,4509),[143, 247, 363, 459, 687, 691, 711, 731, 843, 855, 859, 915, 927, 1003]⟩,
  ⟨(4750,4754),[253, 380, 420, 421, 437, 441, 460, 477, 609, 621, 636, 677, 681, 696, 733, 825, 904, 916, 921, 1021]⟩,
  ⟨(4764,4788),[105, 117, 121, 173, 317, 341, 485, 505, 557, 573, 585, 653, 757, 869, 873, 945, 981]⟩,
  ⟨(4768,4784),[500, 872, 884]⟩,
  ⟨(4774,4778),[95, 135, 139, 150, 155, 239, 278, 279, 367, 370, 371, 383, 426, 463, 466, 467, 478, 523, 539, 622, 627, 639, 682, 695, 699, 707, 718, 722, 734, 810, 822, 823, 846, 850, 863, 902, 903, 907, 922, 1011]⟩,
  ⟨(4788,4812),[118, 302, 342, 398, 486, 490, 746, 758, 762, 870, 890, 942, 946, 970, 982]⟩,
  ⟨(4792,4808),[415, 503, 603, 671, 747, 887, 987]⟩,
  ⟨(5049,5052),[181, 309, 492, 493, 508, 553, 565, 661, 749, 877, 881, 893, 937]⟩,
  ⟨(5063,5086),[373, 377, 633, 725, 1017]⟩]
theorem mark3 : marks (part3.flatMap BandGroup.indices) 0x8933b0fa23953bbb8019b0882103321b01000093233330baa517b3dfb3dffafb319110d313130137f43351df3010d0314903110d33077d17d00f157df577d3ff0d03089b110223071507334f331fb23b481103bd1b9d1fbfd31983bf172fbb7f8f3b3dff3b077f1f8c1fd74db537537f3d9641d72f377dfffdbfd7ffbf7ffffe = some 0xaf7bb8fa2bfd7fbf805ff2c8a71f3bdf259623f7abf778faa7d7f7dfbfdffafbb5f13cdb7b3745fffdbfd7ffb070f071df0b750ffb07ff1ffc6f377dfd77dbff1f9b3cfb710ebb075727377fb35ffabbda3d8bfd1bfddfbfff39cfbf57effb7faffbbdfffb07ff1f8c7fffcdfd77dbff7ffe43d7af777dfffdbfd7ffbf7ffffe := by decide +kernel
theorem ends3 : part3.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict3 : part3.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part4 : List BandGroup := [
  ⟨(5073,5076),[111, 311, 350, 390, 407, 410, 411, 495, 555, 567, 647, 755, 878, 879, 939, 951, 954, 955, 991]⟩,
  ⟨(5087,5110),[362, 374, 430, 458, 474, 726, 730, 858, 910]⟩,
  ⟨(5090,5107),[619, 715]⟩,
  ⟨(5362,5384),[761, 889]⟩,
  ⟨(5372,5374),[366, 438, 719, 919]⟩]
theorem mark4 : marks (part4.flatMap BandGroup.indices) 0xaf7bb8fa2bfd7fbf805ff2c8a71f3bdf259623f7abf778faa7d7f7dfbfdffafbb5f13cdb7b3745fffdbfd7ffb070f071df0b750ffb07ff1ffc6f377dfd77dbff1f9b3cfb710ebb075727377fb35ffabbda3d8bfd1bfddfbfff39cfbf57effb7faffbbdfffb07ff1f8c7fffcdfd77dbff7ffe43d7af777dfffdbfd7ffbf7ffffe = some 0xaf7bb8faabfd7fbf8cdffac8a79f7bdf2796e3f7aff778faa7d7f7dfbfdffafbb7f93cdb7f77cdfffdbfd7ffb070f0f1df0b7d0ffb07ff1ffcef3f7dfd77dbff1f9bbcfb750ebf075767777fbfdffafbda7dcffd5bfddfbfffb9cfbf57effb7faffbbdfffb07ff1f8c7fffcdfd77dbff7ffec3d7af777dfffdbfd7ffbf7ffffe := by decide +kernel
theorem ends4 : part4.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict4 : part4.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2 ++ part3 ++ part4
def tape : Nat := 0xaf7bb8faabfd7fbf8cdffac8a79f7bdf2796e3f7aff778faa7d7f7dfbfdffafbb7f93cdb7f77cdfffdbfd7ffb070f0f1df0b7d0ffb07ff1ffcef3f7dfd77dbff1f9bbcfb750ebf075767777fbfdffafbda7dcffd5bfddfbfffb9cfbf57effb7faffbbdfffb07ff1f8c7fffcdfd77dbff7ffec3d7af777dfffdbfd7ffbf7ffffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark4
  apply marks_append _ _ _ _ _ ?_ mark3
  apply marks_append _ _ _ _ _ ?_ mark2
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 1024 endpoints) := by
  simp [groups,ends0,ends1,ends2,ends3,ends4]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1,strict2,strict3,strict4]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2657
