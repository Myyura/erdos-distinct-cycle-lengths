module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis52

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2694
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(334, 323), (262, 267), (262, 267), (262, 267), (262, 267), (262, 267), (334, 323), (262, 267), (262, 267), (262, 267), (334, 323), (262, 267), (262, 267), (262, 267), (262, 267), (262, 267), (334, 323), (334, 323), (334, 323), (262, 267), (334, 323), (262, 267), (334, 323), (262, 267), (334, 323), (262, 267), (262, 267)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data211.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1192),[1, 6, 16, 28, 448, 512, 768]⟩,
  ⟨(1714,1716),[7, 12, 26, 256, 704]⟩,
  ⟨(1978,1981),[32, 64, 128, 224, 288, 384, 544, 640]⟩,
  ⟨(2240,2248),[2, 3, 4, 8, 10, 24, 27, 99, 104, 105, 111, 115, 192]⟩,
  ⟨(2358,2403),[35, 136]⟩,
  ⟨(2360,2384),[96]⟩,
  ⟨(2502,2515),[33, 80, 144, 225, 289, 400, 545, 656]⟩,
  ⟨(2627,2646),[320, 480, 576, 736, 800, 832, 896, 992]⟩,
  ⟨(2764,2782),[11, 419, 424, 425, 431, 435, 514, 515, 516, 520, 536]⟩,
  ⟨(2894,2908),[5, 9, 14, 15, 18, 19, 20, 25, 30, 31, 97, 98, 100, 101, 110, 112, 114, 116, 117, 120, 121, 127, 416, 608]⟩,
  ⟨(3026,3049),[34, 36, 37, 39, 40, 41, 47, 51, 56, 57, 63, 72, 76, 130, 131, 132, 137, 140, 142, 143, 146, 147, 148, 152, 227, 231, 291, 295, 328, 392, 396, 483, 547, 551, 584, 648, 652, 739, 803, 904]⟩,
  ⟨(3161,3170),[336, 481, 592, 737, 801, 848, 912, 993]⟩,
  ⟨(3288,3316),[160, 258, 259, 260, 264, 280, 675, 680, 681, 687, 691]⟩,
  ⟨(3428,3432),[103, 108, 113, 352, 417, 418, 420, 421, 430, 432, 434, 436, 437, 440, 441, 447, 517, 521, 526, 527, 530, 531, 532, 537, 542, 543, 609, 624, 672, 928]⟩,
  ⟨(3540,3576),[21, 126]⟩,
  ⟨(3550,3583),[59, 74, 138, 251, 315, 394, 571, 650]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x300000000000000010001010100000000000100010000000b000000010000000b00000001000883090001150100010003000101010800008bc31cc33d0000000b00000001833dc33f0001150100000001000101010800008b0100011d0800008b0000000100000001011dd71dc33fd3bf000115018b0883bfdf3ddffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3694,3695),[46, 50, 52, 53, 62, 66, 67, 68, 73, 78, 79, 82, 83, 84, 88, 133, 149, 153, 158, 159, 226, 228, 229, 232, 233, 239, 243, 248, 249, 255, 290, 292, 293, 296, 297, 303, 307, 312, 313, 319, 322, 323, 324, 329, 332, 334, 335, 338, 339, 340, 344, 386, 387, 388, 393, 398, 399, 402, 403, 404, 408, 482, 484, 485, 487, 488, 489, 495, 499, 504, 505, 511, 546, 548, 549, 552, 553, 559, 563, 568, 569, 575, 578, 579, 580, 585, 588, 590, 591, 594, 595, 596, 600, 642, 643, 644, 649, 654, 655, 658, 659, 660, 664, 738, 740, 741, 743, 744, 745, 751, 755, 760, 761, 767, 802, 804, 805, 807, 808, 809, 815, 819, 824, 825, 831, 840, 844, 898, 899, 900, 905, 908, 910, 911, 914, 915, 916, 920, 995, 999]⟩,
  ⟨(3812,3850),[107, 161, 163, 168, 169, 175, 176, 179, 194, 195, 196, 200, 216]⟩,
  ⟨(3956,3962),[106, 109, 119, 123, 261, 265, 270, 271, 274, 275, 276, 281, 286, 287, 353, 368, 423, 428, 433, 615, 620, 625, 673, 674, 676, 677, 686, 688, 690, 692, 693, 696, 697, 703, 929, 944]⟩,
  ⟨(4074,4100),[446, 533]⟩,
  ⟨(4074,4117),[43, 75, 139, 235, 299, 395, 555, 651]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x300000000000000010001010100000000000100010000000b000000010000000b00000001000883090001150100010003000101010800008bc31cc33d0000000b00000001833dc33f0001150100000001000101010800008b0100011d0800008b0000000100000001011dd71dc33fd3bf000115018b0883bfdf3ddffe = some 0x8b0000000000010003011dd31d0000000000011101830883bf00000001830883bf00000001833dc33f011ddf1d00031083011dd31d8b088bbfc33cc33d830883bf00000001c33fd3bf011ddf1d00010003011dd31d8b088bbfc31cc33d8b088bbf0100011d0009830bc33ddf3dcbbfffbf011ddf1dcb3ccbbfdf3ddffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4218,4229),[330, 507, 586, 763, 827, 842, 906, 1019]⟩,
  ⟨(4336,4384),[167, 172, 177, 427, 619]⟩,
  ⟨(4341,4362),[69, 85, 89, 94, 95, 238, 242, 244, 245, 254, 302, 306, 308, 309, 318, 325, 341, 345, 350, 351, 389, 405, 409, 414, 415, 494, 498, 500, 501, 510, 558, 562, 564, 565, 574, 581, 597, 601, 606, 607, 645, 661, 665, 670, 671, 750, 754, 756, 757, 766, 814, 818, 820, 821, 830, 834, 835, 836, 841, 846, 847, 850, 851, 852, 856, 901, 917, 921, 926, 927, 994, 996, 997, 1000, 1001, 1007, 1011, 1016, 1017, 1023]⟩,
  ⟨(4480,4496),[162, 164, 165, 174, 178, 180, 181, 184, 185, 191, 197, 201, 206, 207, 210, 211, 212, 217, 222, 223, 359, 364, 369, 426, 429, 439, 443, 618, 621, 631, 635, 679, 684, 689, 935, 940, 945]⟩,
  ⟨(4608,4624),[277, 702]⟩,
  ⟨(4742,4763),[331, 491, 587, 747, 811, 843, 907, 1003]⟩,
  ⟨(4860,4918),[170, 173, 183, 187, 363, 683, 939]⟩,
  ⟨(4987,5030),[837, 853, 857, 862, 863, 1006, 1010, 1012, 1013, 1022]⟩,
  ⟨(5004,5030),[362, 365, 375, 379, 682, 685, 695, 699, 938, 941, 951, 955]⟩,
  ⟨(5142,5148),[190, 213]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x8b0000000000010003011dd31d0000000000011101830883bf00000001830883bf00000001833dc33f011ddf1d00031083011dd31d8b088bbfc33cc33d830883bf00000001c33fd3bf011ddf1d00010003011dd31d8b088bbfc31cc33d8b088bbf0100011d0009830bc33ddf3dcbbfffbf011ddf1dcb3ccbbfdf3ddffe = some 0xcb3ccbbf0000000008833c83c33ddf3d00000000c33ddf3dcb3ccbbf00000001cb3ccbbf00000001cbbfffbfc33ddf3d08833c83c33ddf3dcb3ccbbfc33cc33dcb3ccbbf00000001cbbfffbfc33ddf3d08833c83c33ddf3dcb3ccbbfc33cc33dcb3ccbbfc33cc33dcbbff7bfc33ddf3dcbbfffbfc33ddf3dcb3ccbbfdf3ddffe := by decide +kernel
theorem ends2 : part2.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0xcb3ccbbf0000000008833c83c33ddf3d00000000c33ddf3dcb3ccbbf00000001cb3ccbbf00000001cbbfffbfc33ddf3d08833c83c33ddf3dcb3ccbbfc33cc33dcb3ccbbf00000001cbbfffbfc33ddf3d08833c83c33ddf3dcb3ccbbfc33cc33dcb3ccbbfc33cc33dcbbff7bfc33ddf3dcbbfffbfc33ddf3dcb3ccbbfdf3ddffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark2
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 1024 endpoints) := by
  simp [groups,ends0,ends1,ends2]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1,strict2]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2694
