module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2916
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(309, 309), (309, 309), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (309, 309), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data29.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1136,1140),[3, 4]⟩,
  ⟨(1420,1425),[16, 128, 209]⟩,
  ⟨(1445,1449),[8, 108, 256, 288]⟩,
  ⟨(1470,1473),[2]⟩,
  ⟨(1988,1995),[19, 131, 210]⟩,
  ⟨(2013,2019),[12, 104, 260, 292]⟩,
  ⟨(2038,2043),[1]⟩,
  ⟨(2272,2280),[81, 82, 193, 194, 328, 332]⟩,
  ⟨(2297,2304),[10, 24, 124, 189, 258, 384, 416, 497]⟩,
  ⟨(2322,2328),[17, 18, 32, 36, 64, 96, 100, 129, 130, 264, 268]⟩,
  ⟨(2556,2565),[66, 266, 270, 409, 413]⟩,
  ⟨(2581,2589),[25, 26, 72, 173, 174, 320, 369, 370, 385, 386]⟩,
  ⟨(2606,2613),[80, 112, 116, 145, 160, 164, 192]⟩,
  ⟨(2631,2637),[44, 352]⟩,
  ⟨(2840,2850),[147, 281, 282, 285, 286, 393, 394, 397, 398]⟩,
  ⟨(2865,2874),[9, 14, 27, 28, 46, 120, 127, 153, 185, 190, 200, 257, 262, 336, 354, 387, 388, 401, 419, 420, 498, 501]⟩,
  ⟨(2890,2898),[113, 114, 117, 118, 161, 162, 165, 166, 208, 300, 360]⟩,
  ⟨(2915,2922),[172, 368]⟩,
  ⟨(3124,3135),[65, 265, 269, 344, 348, 410, 414, 456, 460]⟩,
  ⟨(3149,3159),[29, 30, 61, 62, 76, 137, 138, 169, 170, 201, 202, 273, 274, 324, 337, 338, 373, 374, 389, 390, 481, 482]⟩,
  ⟨(3174,3183),[34, 38, 83, 98, 102, 115, 119, 146, 163, 167, 177, 181, 195, 241, 245, 280, 284, 392, 396]⟩,
  ⟨(3199,3207),[40, 125, 126, 356, 417, 418]⟩,
  ⟨(3433,3444),[13, 31, 42, 45, 74, 88, 123, 154, 157, 186, 203, 204, 261, 322, 339, 340, 353, 358, 391, 402, 405, 423, 448, 502]⟩,
  ⟨(3483,3492),[60, 168, 175, 253, 371, 372, 433, 480]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x660007000011010002009f662677ff007f0157111f111500001011770677772022000000071f0f6622f7ff260e060ff9ff1155010f150770007555ff0f771e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3692,3705),[347, 351, 459, 463]⟩,
  ⟨(3717,3729),[57, 58, 141, 142, 155, 205, 206, 216, 255, 277, 278, 341, 342, 403, 435, 464, 485, 486]⟩,
  ⟨(3742,3753),[33, 37, 97, 101, 178, 182, 242, 246, 283, 287, 302, 316, 362, 376, 395, 399, 428, 441, 488, 509]⟩,
  ⟨(3767,3777),[121, 122, 188, 421, 422, 496]⟩,
  ⟨(3976,3990),[472, 476]⟩,
  ⟨(4001,4014),[41, 73, 78, 91, 92, 158, 207, 321, 326, 343, 357, 406, 451, 452]⟩,
  ⟨(4026,4038),[49, 50, 53, 54, 179, 183, 225, 226, 229, 230, 243, 247, 317, 318, 345, 346, 349, 350, 381, 382, 408, 412, 425, 426, 457, 458, 461, 462, 489, 490]⟩,
  ⟨(4051,4062),[56, 63, 171, 249, 254, 375, 434, 437, 483, 484]⟩,
  ⟨(4285,4299),[159, 220, 251, 407, 439, 468]⟩,
  ⟨(4310,4323),[301, 319, 361, 379, 431, 442, 491, 510]⟩,
  ⟨(4335,4347),[184, 500]⟩,
  ⟨(4569,4584),[77, 95, 325, 455]⟩,
  ⟨(4594,4608),[443, 444, 504, 511]⟩,
  ⟨(4619,4632),[59, 250, 438, 487]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x660007000011010002009f662677ff007f0157111f111500001011770677772022000000071f0f6622f7ff260e060ff9ff1155010f150770007555ff0f771e = some 0xe1770fff1111ff991eee96ff77eeffff69ff0777ffff1177f0007011ff667777eeee00661107ff0f77eeffffee0e660fffff1177990f7707ff667777ff0f771e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xe1770fff1111ff991eee96ff77eeffff69ff0777ffff1177f0007011ff667777eeee00661107ff0f77eeffffee0e660fffff1177990f7707ff667777ff0f771e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2916
