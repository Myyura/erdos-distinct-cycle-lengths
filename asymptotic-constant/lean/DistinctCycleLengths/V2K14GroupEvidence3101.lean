module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis25

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3101
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(349, 354), (349, 354), (295, 291), (295, 291), (289, 293), (289, 293), (289, 293), (289, 293), (278, 275), (295, 291), (278, 275), (289, 293), (289, 293), (295, 291), (295, 291), (289, 293), (289, 293), (289, 293), (289, 293), (289, 293), (289, 293), (278, 275), (295, 291), (295, 291), (295, 291)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data102.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1146),[8, 14]⟩,
  ⟨(1164,1180),[2, 5]⟩,
  ⟨(1445,1465),[48, 96, 144, 192, 864, 912]⟩,
  ⟨(1565,1587),[16, 64]⟩,
  ⟨(1714,1736),[1, 3, 4, 6, 10, 11, 12, 13]⟩,
  ⟨(1734,1758),[80, 240, 768, 928]⟩,
  ⟨(1854,1880),[32, 128]⟩,
  ⟨(2084,2090),[256, 257, 288, 289, 512, 513, 640, 641]⟩,
  ⟨(2296,2326),[9, 15]⟩,
  ⟨(2312,2344),[160, 848, 1008]⟩,
  ⟨(2373,2383),[272, 273, 352, 353, 576, 577, 656, 657]⟩,
  ⟨(2432,2466),[112, 208, 800, 896]⟩,
  ⟨(2601,2637),[816, 960]⟩,
  ⟨(2672,2674),[258, 259, 260, 261, 264, 266, 269, 271, 290, 291, 292, 293, 296, 298, 301, 303, 514, 515, 516, 517, 520, 522, 525, 527, 642, 643, 644, 645, 648, 650, 653, 655]⟩,
  ⟨(2721,2759),[176, 224, 784, 832, 944, 992]⟩,
  ⟨(2951,2969),[304, 305, 320, 321, 400, 401, 480, 481, 528, 529, 608, 609, 688, 689, 704, 705]⟩,
  ⟨(2963,2965),[274, 275, 276, 277, 280, 282, 285, 287, 354, 355, 356, 357, 360, 362, 365, 367, 578, 579, 580, 581, 584, 586, 589, 591, 658, 659, 660, 661, 664, 666, 669, 671]⟩,
  ⟨(3222,3230),[267, 268, 299, 300, 523, 524, 651, 652]⟩,
  ⟨(3240,3262),[336, 337, 368, 369, 384, 385, 416, 417, 464, 465, 496, 497, 544, 545, 592, 593, 624, 625, 672, 673, 720, 721, 752, 753]⟩,
  ⟨(3254,3264),[262, 263, 294, 295, 518, 519, 646, 647]⟩,
  ⟨(3515,3519),[283, 284, 363, 364, 587, 588, 667, 668]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1000100000001000100010001000100000001000100010001000100010001000300000003000300030003bd3fbdff000300030003bd3f000000030003bdff000300030003000000000003000300030003bd3f000300030003bdffbd3fbdff000100010001000100010001000100010001000100010001000100010001ff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3541,3551),[306, 307, 308, 309, 312, 314, 317, 319, 322, 323, 324, 325, 328, 330, 333, 335, 402, 403, 404, 405, 408, 410, 413, 415, 482, 483, 484, 485, 488, 490, 493, 495, 530, 531, 532, 533, 536, 538, 541, 543, 610, 611, 612, 613, 616, 618, 621, 623, 690, 691, 692, 693, 696, 698, 701, 703, 706, 707, 708, 709, 712, 714, 717, 719]⟩,
  ⟨(3547,3553),[278, 279, 358, 359, 582, 583, 662, 663]⟩,
  ⟨(3830,3844),[338, 339, 340, 341, 344, 346, 349, 351, 370, 371, 372, 373, 376, 378, 381, 383, 386, 387, 388, 389, 392, 394, 397, 399, 418, 419, 420, 421, 424, 426, 429, 431, 466, 467, 468, 469, 472, 474, 477, 479, 498, 499, 500, 501, 504, 506, 509, 511, 546, 547, 548, 549, 552, 554, 557, 559, 594, 595, 596, 597, 600, 602, 605, 607, 626, 627, 628, 629, 632, 634, 637, 639, 674, 675, 676, 677, 680, 682, 685, 687, 722, 723, 724, 725, 728, 730, 733, 735, 754, 755, 756, 757, 760, 762, 765, 767]⟩,
  ⟨(4097,4101),[315, 316, 331, 332, 411, 412, 491, 492, 539, 540, 619, 620, 699, 700, 715, 716]⟩,
  ⟨(4131,4133),[310, 311, 326, 327, 406, 407, 486, 487, 534, 535, 614, 615, 694, 695, 710, 711]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1000100000001000100010001000100000001000100010001000100010001000300000003000300030003bd3fbdff000300030003bd3f000000030003bdff000300030003000000000003000300030003bd3f000300030003bdffbd3fbdff000100010001000100010001000100010001000100010001000100010001ff7e = some 0x1000100000001000100010001000100000001000100010001000100010001a53f0000a53fbdffbdffa53fbdffbdffa53fbdffa53fbdff0000a53fbdffbdffa53fbdffa53f00000000a53fbdffa53fa53fbdffa53fbdffbdffbdffbdffbdff000100010001000100010001000100010001000100010001000100010001ff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(4386,4394),[347, 348, 379, 380, 395, 396, 427, 428, 475, 476, 507, 508, 555, 556, 603, 604, 635, 636, 683, 684, 731, 732, 763, 764]⟩,
  ⟨(4420,4426),[342, 343, 374, 375, 390, 391, 422, 423, 470, 471, 502, 503, 550, 551, 598, 599, 630, 631, 678, 679, 726, 727, 758, 759]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x1000100000001000100010001000100000001000100010001000100010001a53f0000a53fbdffbdffa53fbdffbdffa53fbdffa53fbdff0000a53fbdffbdffa53fbdffa53f00000000a53fbdffa53fa53fbdffa53fbdffbdffbdffbdffbdff000100010001000100010001000100010001000100010001000100010001ff7e = some 0x1000100000001000100010001000100000001000100010001000100010001bdff0000bdffbdffbdffbdffbdffbdffbdffbdffbdffbdff0000bdffbdffbdffbdffbdffbdff00000000bdffbdffbdffbdffbdffbdffbdffbdffbdffbdffbdff000100010001000100010001000100010001000100010001000100010001ff7e := by decide +kernel
theorem ends2 : part2.all (groupCheck 1024 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0x1000100000001000100010001000100000001000100010001000100010001bdff0000bdffbdffbdffbdffbdffbdffbdffbdffbdffbdff0000bdffbdffbdffbdffbdffbdff00000000bdffbdffbdffbdffbdffbdffbdffbdffbdffbdffbdff000100010001000100010001000100010001000100010001000100010001ff7e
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3101
