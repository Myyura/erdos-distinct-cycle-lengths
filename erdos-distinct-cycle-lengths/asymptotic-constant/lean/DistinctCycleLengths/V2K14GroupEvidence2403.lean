module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis10

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2403
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 252), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284), (283, 284)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data40.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1136),[4, 6, 8, 9]⟩,
  ⟨(1415,1420),[32, 64, 209, 418]⟩,
  ⟨(1667,1672),[16, 256]⟩,
  ⟨(1698,1704),[1, 2]⟩,
  ⟨(1981,1988),[34, 36, 38, 65, 72, 73, 216, 420]⟩,
  ⟨(2233,2240),[17, 20, 24, 25, 128, 258, 260, 262, 264]⟩,
  ⟨(2264,2272),[144, 145, 152, 241, 371, 384, 386, 388, 482]⟩,
  ⟨(2516,2524),[48, 50, 52, 81, 160, 162, 164, 192, 193, 200, 290, 320, 321, 328]⟩,
  ⟨(2547,2556),[208, 306, 307, 314, 337, 339, 341, 416]⟩,
  ⟨(2799,2808),[18, 21, 28, 29, 132, 136, 224, 225, 226, 227, 228, 229, 232, 234, 236, 257, 266, 268, 270, 400]⟩,
  ⟨(2830,2840),[153, 243, 245, 247, 248, 272, 273, 274, 275, 276, 277, 280, 282, 284, 373, 378, 390, 483, 484, 490, 491]⟩,
  ⟨(3082,3092),[49, 51, 53, 54, 56, 57, 58, 59, 60, 61, 85, 88, 89, 166, 168, 170, 172, 196, 197, 201, 204, 292, 294, 298, 322, 323, 324, 325, 326, 327, 329, 330, 332, 334]⟩,
  ⟨(3113,3124),[176, 177, 184, 308, 309, 315, 316, 343, 344, 346, 348, 448, 450, 452]⟩,
  ⟨(3365,3376),[19, 26, 27, 113, 115, 117, 129, 130, 140, 230, 231, 233, 235, 237, 238, 259, 261, 263, 354, 355, 362, 401, 402, 404, 406, 408, 409, 499]⟩,
  ⟨(3396,3408),[240, 250, 252, 254, 278, 279, 281, 283, 285, 286, 369, 370, 380, 480, 485, 492, 493]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x83c3d000000150000001503570055142e040c15aa57ff1c3c04547fff55ff55ab7fff010313330103155503031117002a0000032203033f7f00553f3f0356 := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3648,3660),[55, 62, 63, 83, 92, 93, 161, 163, 165, 174, 194, 195, 202, 205, 291, 300, 302, 331, 333, 335, 432, 464]⟩,
  ⟨(3679,3692),[178, 179, 180, 181, 182, 183, 185, 186, 188, 190, 304, 305, 312, 317, 336, 338, 340, 350, 449, 451, 453, 454, 456, 457, 458, 459, 460, 461]⟩,
  ⟨(3931,3944),[119, 120, 121, 122, 123, 124, 125, 133, 138, 239, 356, 357, 358, 359, 363, 364, 366, 403, 405, 407, 410, 411, 412, 413, 414, 415, 501, 503, 506, 507]⟩,
  ⟨(3962,3976),[242, 244, 246, 287, 372, 376, 481, 488, 489]⟩,
  ⟨(4214,4228),[90, 91, 167, 203, 293, 295, 433, 440, 441, 466, 468, 470]⟩,
  ⟨(4245,4260),[187, 189, 191, 313, 342, 455, 462, 463]⟩,
  ⟨(4497,4512),[126, 127, 131, 365, 367, 496, 508, 509, 510, 511]⟩,
  ⟨(4528,4544),[368]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x83c3d000000150000001503570055142e040c15aa57ff1c3c04547fff55ff55ab7fff010313330103155503031117002a0000032203033f7f00553f3f0356 = some 0xfca93f3f0055ffff03030015ffff0055153ffcfc55ffffff3f3f54fcffff55ff55ffffff01033f3fffff55ff0303153fffaa00003f2a0303ffff00553f3f0356 := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xfca93f3f0055ffff03030015ffff0055153ffcfc55ffffff3f3f54fcffff55ff55ffffff01033f3fffff55ff0303153fffaa00003f2a0303ffff00553f3f0356
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2403
