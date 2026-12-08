module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis53

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1995
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(352, 345), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (242, 245), (352, 345), (352, 345), (352, 345), (352, 345), (242, 245), (242, 245), (352, 345), (352, 345), (352, 345), (352, 345)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data213.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1180,1188),[1, 3, 6, 12, 120, 192, 384, 512, 768]⟩,
  ⟨(1670,1672),[2, 5, 10, 116, 184, 256, 320, 513, 640]⟩,
  ⟨(2156,2160),[4, 9, 114, 128, 180, 257, 312, 514, 576]⟩,
  ⟨(2178,2205),[16, 32]⟩,
  ⟨(2640,2650),[8, 64, 113, 129, 178, 258, 308, 516, 568]⟩,
  ⟨(2882,2895),[17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 80, 81, 82, 84, 88, 96, 97, 98, 100, 104, 144, 145, 146, 148, 152, 160, 161, 162, 164, 168, 208, 224, 272, 273, 274, 276, 280, 288, 289, 290, 292, 296, 336, 352, 400, 416, 528, 529, 530, 532, 536, 544, 545, 546, 548, 552, 592, 608, 656, 672, 784, 800]⟩,
  ⟨(3124,3140),[56, 65, 112, 130, 177, 260, 306, 520, 564]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x100010001000000000000000000000001000100010000000100010001011001170117011700000000000000000000000100010001000000010001000101140117011700170000000100010001011601170117000701170117011700030100177f177f177e := by decide +kernel
theorem ends0 : part0.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3585,3586),[23, 27, 29, 30, 31, 39, 43, 45, 46, 47, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 147, 149, 150, 151, 153, 154, 155, 156, 157, 158, 163, 165, 166, 167, 169, 170, 171, 172, 173, 174, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 225, 226, 227, 228, 229, 230, 232, 233, 234, 236, 275, 277, 278, 279, 281, 282, 283, 284, 285, 286, 291, 293, 294, 295, 297, 298, 299, 300, 301, 302, 337, 338, 339, 340, 341, 342, 344, 345, 346, 348, 353, 354, 355, 356, 357, 358, 360, 361, 362, 364, 401, 402, 403, 404, 405, 406, 408, 409, 410, 412, 417, 418, 419, 420, 421, 422, 424, 425, 426, 428, 464, 465, 466, 468, 472, 480, 481, 482, 484, 488, 531, 533, 534, 535, 537, 538, 539, 540, 541, 542, 547, 549, 550, 551, 553, 554, 555, 556, 557, 558, 593, 594, 595, 596, 597, 598, 600, 601, 602, 604, 609, 610, 611, 612, 613, 614, 616, 617, 618, 620, 657, 658, 659, 660, 661, 662, 664, 665, 666, 668, 673, 674, 675, 676, 677, 678, 680, 681, 682, 684, 720, 721, 722, 724, 728, 736, 737, 738, 740, 744, 785, 786, 787, 788, 789, 790, 792, 793, 794, 796, 801, 802, 803, 804, 805, 806, 808, 809, 810, 812, 848, 849, 850, 852, 856, 864, 865, 866, 868, 872, 912, 913, 914, 916, 920, 928, 929, 930, 932, 936, 976, 992]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x100010001000000000000000000000001000100010000000100010001011001170117011700000000000000000000000100010001000000010001000101140117011700170000000100010001011601170117000701170117011700030100177f177f177e = some 0x100010000000001170117000000000117011700000000177f177f000100000117011700000000177f177f00010000177f177f000101107fff7fff011700000117011700000000177f177f00010000177f177f000101147fff7fff00170000177f177f000101167fff7fff000701177fff7fff00030100ffffffff177e := by decide +kernel
theorem ends1 : part1.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(3608,3630),[52, 57, 66, 132, 176, 264, 305, 562, 624]⟩,
  ⟨(4092,4120),[50, 53, 58, 68, 136, 304, 368, 561, 688]⟩,
  ⟨(4275,4290),[95, 111, 159, 175, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 287, 303, 343, 347, 349, 350, 351, 359, 363, 365, 366, 367, 407, 411, 413, 414, 415, 423, 427, 429, 430, 431, 467, 469, 470, 471, 473, 474, 475, 476, 477, 478, 483, 485, 486, 487, 489, 490, 491, 492, 493, 494, 543, 559, 599, 603, 605, 606, 607, 615, 619, 621, 622, 623, 663, 667, 669, 670, 671, 679, 683, 685, 686, 687, 723, 725, 726, 727, 729, 730, 731, 732, 733, 734, 739, 741, 742, 743, 745, 746, 747, 748, 749, 750, 791, 795, 797, 798, 799, 807, 811, 813, 814, 815, 851, 853, 854, 855, 857, 858, 859, 860, 861, 862, 867, 869, 870, 871, 873, 874, 875, 876, 877, 878, 915, 917, 918, 919, 921, 922, 923, 924, 925, 926, 931, 933, 934, 935, 937, 938, 939, 940, 941, 942, 977, 978, 979, 980, 981, 982, 984, 985, 986, 988, 993, 994, 995, 996, 997, 998, 1000, 1001, 1002, 1004]⟩,
  ⟨(4576,4610),[49, 51, 54, 60, 72, 240, 432, 560, 816]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x100010000000001170117000000000117011700000000177f177f000100000117011700000000177f177f00010000177f177f000101107fff7fff011700000117011700000000177f177f00010000177f177f000101147fff7fff00170000177f177f000101167fff7fff000701177fff7fff00030100ffffffff177e = some 0x177f177f000000007fff7fff000000007fff7fff00000001ffffffff000100007fff7fff00000001ffffffff00010001ffffffff00010117ffffffff011700007fff7fff00000001ffffffff00010001ffffffff00010117ffffffff01170001ffffffff00010117ffffffff01170117ffffffff0117177effffffff177e := by decide +kernel
theorem ends2 : part2.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part3 : List BandGroup := [
  ⟨(4965,4994),[479, 495, 735, 751, 863, 879, 927, 943, 983, 987, 989, 990, 991, 999, 1003, 1005, 1006, 1007]⟩]
theorem mark3 : marks (part3.flatMap BandGroup.indices) 0x177f177f000000007fff7fff000000007fff7fff00000001ffffffff000100007fff7fff00000001ffffffff00010001ffffffff00010117ffffffff011700007fff7fff00000001ffffffff00010001ffffffff00010117ffffffff01170001ffffffff00010117ffffffff01170117ffffffff0117177effffffff177e = some 0xffffffff00000000ffffffff00000000ffffffff00000001ffffffff00010000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170001ffffffff00010117ffffffff01170117ffffffff0117177effffffff177e := by decide +kernel
theorem ends3 : part3.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict3 : part3.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2 ++ part3
def tape : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000001ffffffff00010000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170000ffffffff00000001ffffffff00010001ffffffff00010117ffffffff01170001ffffffff00010117ffffffff01170117ffffffff0117177effffffff177e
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1995
