module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis53

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2822
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 279), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (266, 269), (284, 279), (284, 279), (284, 279), (296, 291), (266, 269), (266, 269), (284, 279), (284, 279), (284, 279), (284, 279)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data214.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1096,1100),[1, 3, 6, 12, 384, 512, 768]⟩,
  ⟨(1108,1112),[120, 192]⟩,
  ⟨(1632,1634),[2, 5, 10, 184, 256, 513, 640]⟩,
  ⟨(1644,1646),[116, 320]⟩,
  ⟨(2164,2172),[4, 9, 128, 180, 257, 312, 514]⟩,
  ⟨(2176,2184),[114, 576]⟩,
  ⟨(2678,2700),[16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 144, 160, 272, 288, 528, 544]⟩,
  ⟨(2690,2712),[80, 96]⟩,
  ⟨(2696,2710),[8, 129, 178, 258, 308, 516, 568]⟩,
  ⟨(2708,2722),[64, 113]⟩,
  ⟨(3228,3248),[56, 130, 177, 260, 306, 520, 564]⟩,
  ⟨(3240,3260),[65, 112]⟩,
  ⟨(3246,3258),[19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 161, 162, 163, 164, 165, 166, 168, 169, 170, 172, 273, 274, 275, 276, 277, 278, 280, 281, 282, 284, 289, 290, 291, 292, 293, 294, 296, 297, 298, 300, 400, 401, 402, 404, 408, 416, 417, 418, 420, 424, 529, 530, 531, 532, 533, 534, 536, 537, 538, 540, 545, 546, 547, 548, 549, 550, 552, 553, 554, 556, 656, 657, 658, 660, 664, 672, 673, 674, 676, 680, 784, 785, 786, 788, 792, 800, 801, 802, 804, 808, 912, 928]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100010000000000000000000000000117011700010000000000000000000001170117000100000000000000010110177f177f01170000000000000000000001170117000100000000000000010114177f177f001700000000000000010116177f177f0007011700010001000301007fff7fff177e := by decide +kernel
theorem ends0 : part0.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3258,3270),[81, 82, 83, 84, 85, 86, 88, 89, 90, 92, 97, 98, 99, 100, 101, 102, 104, 105, 106, 108, 208, 209, 210, 212, 216, 224, 225, 226, 228, 232, 336, 337, 338, 340, 344, 352, 353, 354, 356, 360, 464, 480, 592, 593, 594, 596, 600, 608, 609, 610, 612, 616, 720, 736, 848, 864]⟩,
  ⟨(3760,3786),[52, 57, 132, 176, 264, 305, 562]⟩,
  ⟨(3772,3798),[66, 624]⟩,
  ⟨(3814,3816),[31, 47, 151, 155, 157, 158, 159, 167, 171, 173, 174, 175, 279, 283, 285, 286, 287, 295, 299, 301, 302, 303, 403, 405, 406, 407, 409, 410, 411, 412, 413, 414, 419, 421, 422, 423, 425, 426, 427, 428, 429, 430, 535, 539, 541, 542, 543, 551, 555, 557, 558, 559, 659, 661, 662, 663, 665, 666, 667, 668, 669, 670, 675, 677, 678, 679, 681, 682, 683, 684, 685, 686, 787, 789, 790, 791, 793, 794, 795, 796, 797, 798, 803, 805, 806, 807, 809, 810, 811, 812, 813, 814, 913, 914, 915, 916, 917, 918, 920, 921, 922, 924, 929, 930, 931, 932, 933, 934, 936, 937, 938, 940]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100010000000000000000000000000117011700010000000000000000000001170117000100000000000000010110177f177f01170000000000000000000001170117000100000000000000010114177f177f001700000000000000010116177f177f0007011700010001000301007fff7fff177e = some 0x177f177f0000000000010001000000007fff7fff0001000000010001000000007fff7fff000100010117011700010114ffffffff0117000000010001000000007fff7fff000100000117011700010116ffffffff011700000117011700010117ffffffff00170117177f177f00070310ffffffff177e := by decide +kernel
theorem ends1 : part1.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(3826,3828),[87, 91, 93, 94, 95, 103, 107, 109, 110, 111, 211, 213, 214, 215, 217, 218, 219, 220, 221, 222, 227, 229, 230, 231, 233, 234, 235, 236, 237, 238, 339, 341, 342, 343, 345, 346, 347, 348, 349, 350, 355, 357, 358, 359, 361, 362, 363, 364, 365, 366, 465, 466, 467, 468, 469, 470, 472, 473, 474, 476, 481, 482, 483, 484, 485, 486, 488, 489, 490, 492, 595, 597, 598, 599, 601, 602, 603, 604, 605, 606, 611, 613, 614, 615, 617, 618, 619, 620, 621, 622, 721, 722, 723, 724, 725, 726, 728, 729, 730, 732, 737, 738, 739, 740, 741, 742, 744, 745, 746, 748, 849, 850, 851, 852, 853, 854, 856, 857, 858, 860, 865, 866, 867, 868, 869, 870, 872, 873, 874, 876, 976, 977, 978, 980, 984, 992, 993, 994, 996, 1000]⟩,
  ⟨(4292,4324),[50, 53, 58, 136, 304, 561, 688]⟩,
  ⟨(4304,4336),[68, 368]⟩,
  ⟨(4374,4382),[415, 431, 671, 687, 799, 815, 919, 923, 925, 926, 927, 935, 939, 941, 942, 943]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x177f177f0000000000010001000000007fff7fff0001000000010001000000007fff7fff000100010117011700010114ffffffff0117000000010001000000007fff7fff000100000117011700010116ffffffff011700000117011700010117ffffffff00170117177f177f00070310ffffffff177e = some 0x117011700000000ffffffff00000000177f177f00000000ffffffff00010000177f177f00000001ffffffff000100017fff7fff00010116ffffffff01170000177f177f00000000ffffffff000100017fff7fff00010117ffffffff011700007fff7fff00010117ffffffff01170117ffffffff00170734ffffffff177e := by decide +kernel
theorem ends2 : part2.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part3 : List BandGroup := [
  ⟨(4386,4394),[223, 239, 351, 367, 471, 475, 477, 478, 479, 487, 491, 493, 494, 495, 607, 623, 727, 731, 733, 734, 735, 743, 747, 749, 750, 751, 855, 859, 861, 862, 863, 871, 875, 877, 878, 879, 979, 981, 982, 983, 985, 986, 987, 988, 989, 990, 995, 997, 998, 999, 1001, 1002, 1003, 1004, 1005, 1006]⟩,
  ⟨(4788,4842),[48]⟩,
  ⟨(4824,4862),[49, 51, 54, 60, 432, 560, 816]⟩,
  ⟨(4836,4874),[72, 240]⟩,
  ⟨(4944,4962),[991, 1007]⟩]
theorem mark3 : marks (part3.flatMap BandGroup.indices) 0x117011700000000ffffffff00000000177f177f00000000ffffffff00010000177f177f00000001ffffffff000100017fff7fff00010116ffffffff01170000177f177f00000000ffffffff000100017fff7fff00010117ffffffff011700007fff7fff00010117ffffffff01170117ffffffff00170734ffffffff177e = some 0xffffffff00000000ffffffff00000000ffffffff00000001ffffffff00010000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170001ffffffff00010117ffffffff01170117ffffffff0117177fffffffff177e := by decide +kernel
theorem ends3 : part3.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict3 : part3.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2 ++ part3
def tape : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000001ffffffff00010000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170001ffffffff00010117ffffffff01170117ffffffff0117177fffffffff177e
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2822
