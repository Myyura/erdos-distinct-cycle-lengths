module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis32

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2794
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 275), (289, 282), (272, 275), (289, 282), (272, 275), (272, 275), (272, 275), (272, 275), (289, 282), (272, 275), (272, 275), (272, 275), (289, 282), (272, 275), (272, 275), (289, 282), (289, 282), (272, 275), (289, 282), (272, 275), (289, 282), (272, 275), (272, 275), (272, 275), (289, 282), (272, 275), (272, 275)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data129.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1122),[1, 6, 12, 256, 448]⟩,
  ⟨(1664,1666),[7, 10, 32, 64, 112, 128, 192, 224, 288, 384, 512]⟩,
  ⟨(1938,1939),[2, 3, 4, 8, 531, 536, 537, 543]⟩,
  ⟨(2210,2214),[11, 48, 124, 144, 432, 513, 544, 640, 768]⟩,
  ⟨(2228,2244),[16, 96, 320, 480, 528, 608]⟩,
  ⟨(2448,2475),[56, 643]⟩,
  ⟨(2482,2489),[24, 120, 515, 611]⟩,
  ⟨(2503,2516),[5, 9, 14, 15, 530, 532, 533, 542]⟩,
  ⟨(2754,2764),[60, 122, 156, 160, 176, 444, 519, 545, 641, 704, 769]⟩,
  ⟨(2778,2788),[28, 80, 240, 272, 304, 336, 352, 400, 416, 496, 529, 540, 576, 609, 736, 800, 832, 896, 928, 992]⟩,
  ⟨(3026,3039),[50, 51, 52, 57, 62, 63, 66, 67, 68, 72, 130, 131, 132, 136, 152, 248, 280, 312, 386, 387, 388, 392, 440, 504, 547, 563, 568, 569, 575, 579, 642, 644, 645, 648, 649, 655, 755, 760, 761, 767, 771, 819, 824, 825, 831, 835, 899, 931]⟩,
  ⟨(3053,3060),[18, 19, 20, 25, 30, 31, 114, 115, 116, 121, 126, 127, 514, 516, 517, 520, 521, 527, 610, 612, 613, 616, 617, 623]⟩,
  ⟨(3298,3314),[58, 123, 154, 188, 442, 523, 539, 551, 647, 705, 775]⟩,
  ⟨(3328,3332),[26, 92, 208, 252, 284, 316, 348, 412, 508, 535, 538, 541, 560, 577, 592, 615, 656, 672, 737, 752, 801, 816, 833, 897, 912, 929, 993]⟩,
  ⟨(3570,3589),[184, 216, 675, 707]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3000000000000000b0001000b000000000000000b830900030000008b830900030000000b00000009000183bf000083bf0001000b8309008bffbf8bbf1101000100000001150100011001011d000000011001000111010001110100011101000101010001110100011501011ddf1d00011001011dd71d0001d71ddffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3603,3604),[53, 69, 73, 78, 79, 88, 98, 99, 100, 104, 133, 137, 142, 143, 146, 147, 148, 153, 158, 159, 242, 243, 244, 249, 254, 255, 274, 275, 276, 281, 286, 287, 306, 307, 308, 313, 318, 319, 322, 323, 324, 328, 344, 389, 393, 398, 399, 408, 434, 435, 436, 441, 446, 447, 498, 499, 500, 505, 510, 511, 546, 548, 549, 552, 553, 559, 562, 564, 565, 574, 578, 580, 581, 584, 585, 591, 627, 632, 633, 639, 654, 739, 754, 756, 757, 766, 770, 772, 773, 776, 777, 783, 803, 818, 820, 821, 830, 834, 836, 837, 840, 841, 847, 898, 900, 901, 904, 905, 911, 930, 932, 933, 936, 937, 943, 995, 1011, 1016, 1017, 1023]⟩,
  ⟨(3617,3638),[21, 117, 526, 622]⟩,
  ⟨(3842,3864),[59, 155, 186, 443, 555, 651, 688, 711, 779]⟩,
  ⟨(3876,3878),[27, 90, 220, 250, 282, 314, 346, 410, 506, 561, 572, 583, 593, 604, 619, 657, 668, 673, 743, 753, 764, 807, 817, 828, 839, 903, 913, 924, 935, 999]⟩,
  ⟨(3892,3910),[848, 1008]⟩,
  ⟨(4114,4139),[162, 163, 164, 168, 691, 696, 697, 703]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x3000000000000000b0001000b000000000000000b830900030000008b830900030000000b00000009000183bf000083bf0001000b8309008bffbf8bbf1101000100000001150100011001011d000000011001000111010001110100011101000101010001110100011501011ddf1d00011001011dd71d0001d71ddffe = some 0x8309008b00000000000083bf100383bf00000000000183bfd33f008b00008bbfd33f008b0000008b8309000b1003cbbf8308cbbf100383bfd33f8bbfffbfcbbfd71d000100000001df1d00011501c33d000000011501011dd71d0001d71d0001d71d0001110100011501011ddf1dc33ddf3d011d1501c33ddf3d0001df3ddffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4148,4153),[178, 179, 180, 185, 190, 191, 210, 211, 212, 217, 222, 223, 354, 355, 356, 360, 418, 419, 420, 424, 674, 676, 677, 680, 681, 687, 706, 708, 709, 712, 713, 719, 883, 888, 889, 895, 947, 952, 953, 959]⟩,
  ⟨(4167,4182),[82, 83, 84, 89, 94, 95, 101, 105, 110, 111, 149, 245, 277, 309, 325, 329, 334, 335, 338, 339, 340, 345, 350, 351, 402, 403, 404, 409, 414, 415, 437, 501, 558, 590, 626, 628, 629, 638, 738, 740, 741, 744, 745, 751, 782, 802, 804, 805, 808, 809, 815, 846, 910, 942, 994, 996, 997, 1000, 1001, 1007, 1010, 1012, 1013, 1022]⟩,
  ⟨(4386,4414),[187, 571, 603, 635, 667, 689, 700, 715, 763, 827, 923]⟩,
  ⟨(4420,4428),[91, 218, 251, 283, 315, 347, 411, 507, 567, 570, 573, 587, 599, 602, 605, 663, 666, 669, 679, 747, 759, 762, 765, 811, 823, 826, 829, 843, 907, 919, 922, 925, 939, 1003]⟩,
  ⟨(4442,4454),[849, 860, 1009, 1020]⟩,
  ⟨(4692,4703),[165, 169, 174, 175, 690, 692, 693, 702]⟩,
  ⟨(4717,4726),[181, 213, 357, 361, 366, 367, 421, 425, 430, 431, 686, 718, 882, 884, 885, 894, 946, 948, 949, 958]⟩,
  ⟨(4731,4760),[85, 341, 405, 750, 814, 1006]⟩,
  ⟨(4930,4964),[695, 698, 701, 891, 955]⟩,
  ⟨(4964,4978),[219, 683, 859, 1019]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x8309008b00000000000083bf100383bf00000000000183bfd33f008b00008bbfd33f008b0000008b8309000b1003cbbf8308cbbf100383bfd33f8bbfffbfcbbfd71d000100000001df1d00011501c33d000000011501011dd71d0001d71d0001d71d0001110100011501011ddf1dc33ddf3d011d1501c33ddf3d0001df3ddffe = some 0xdb3fcbbf00000000cb3ccbbf3c83cbbfcb3c00001803cbbfffbfcbbf0000cbbfffbfcbbf0000cbbff7bfcbbf3c83cbbfcb3ccbbf3c83cbbfffbfcbbfffbfcbbfdf3d000100000001df3dc33ddf3dc33d0000c33ddf3dc33ddf3d0001df3d0001df3d0001df3d0001df3dc33ddf3dc33ddf3dc33ddf3dc33ddf3d0001df3ddffe := by decide +kernel
theorem ends2 : part2.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part3 : List BandGroup := [
  ⟨(4992,4998),[855, 858, 861, 1015, 1018, 1021]⟩]
theorem mark3 : marks (part3.flatMap BandGroup.indices) 0xdb3fcbbf00000000cb3ccbbf3c83cbbfcb3c00001803cbbfffbfcbbf0000cbbfffbfcbbf0000cbbff7bfcbbf3c83cbbfcb3ccbbf3c83cbbfffbfcbbfffbfcbbfdf3d000100000001df3dc33ddf3dc33d0000c33ddf3dc33ddf3d0001df3d0001df3d0001df3d0001df3dc33ddf3dc33ddf3dc33ddf3dc33ddf3d0001df3ddffe = some 0xffbfcbbf00000000cb3ccbbf3c83cbbfcb3c00003c83cbbfffbfcbbf0000cbbfffbfcbbf0000cbbff7bfcbbf3c83cbbfcb3ccbbf3c83cbbfffbfcbbfffbfcbbfdf3d000100000001df3dc33ddf3dc33d0000c33ddf3dc33ddf3d0001df3d0001df3d0001df3d0001df3dc33ddf3dc33ddf3dc33ddf3dc33ddf3d0001df3ddffe := by decide +kernel
theorem ends3 : part3.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict3 : part3.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2 ++ part3
def tape : Nat := 0xffbfcbbf00000000cb3ccbbf3c83cbbfcb3c00003c83cbbfffbfcbbf0000cbbfffbfcbbf0000cbbff7bfcbbf3c83cbbfcb3ccbbf3c83cbbfffbfcbbfffbfcbbfdf3d000100000001df3dc33ddf3dc33d0000c33ddf3dc33ddf3d0001df3d0001df3d0001df3d0001df3dc33ddf3dc33ddf3dc33ddf3dc33ddf3d0001df3ddffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark3
  apply marks_append _ _ _ _ _ ?_ mark2
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 1024 endpoints) := by
  simp [groups,ends0,ends1,ends2,ends3]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1,strict2,strict3]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2794
