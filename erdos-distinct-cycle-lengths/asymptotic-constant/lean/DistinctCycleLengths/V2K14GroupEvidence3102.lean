module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3102
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(367, 362), (367, 362), (240, 244), (252, 255), (210, 205), (210, 205), (300, 305), (300, 305), (312, 317), (312, 317), (367, 362), (312, 317), (312, 317), (367, 362), (367, 362), (367, 362), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317), (312, 317)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data1.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1086,1101),[192, 256]⟩,
  ⟨(1134,1154),[384]⟩,
  ⟨(1416,1438),[2, 4]⟩,
  ⟨(1496,1521),[128, 320]⟩,
  ⟨(1536,1561),[5, 10]⟩,
  ⟨(1560,1585),[3, 12, 53, 58]⟩,
  ⟨(1728,1755),[1, 8]⟩,
  ⟨(1848,1878),[6, 48]⟩,
  ⟨(1858,1888),[64]⟩,
  ⟨(1872,1902),[15, 57]⟩,
  ⟨(2108,2112),[16, 32, 80, 96]⟩,
  ⟨(2132,2135),[17, 40, 81, 104]⟩,
  ⟨(2352,2389),[7, 14, 49, 56]⟩,
  ⟨(2420,2429),[21, 42, 85, 106]⟩,
  ⟨(2444,2452),[18, 36, 82, 100]⟩,
  ⟨(2472,2512),[9, 63]⟩,
  ⟨(2474,2475),[144, 160, 208, 224, 272, 288, 336, 352]⟩,
  ⟨(2496,2536),[54]⟩,
  ⟨(2497,2499),[145, 168, 209, 232, 273, 296, 337, 360]⟩,
  ⟨(2664,2706),[11, 13, 50, 52, 59, 61]⟩,
  ⟨(2784,2829),[51, 60]⟩,
  ⟨(2787,2791),[149, 170, 213, 234, 277, 298, 341, 362]⟩,
  ⟨(2811,2814),[146, 164, 210, 228, 274, 292, 338, 356]⟩,
  ⟨(2836,2842),[400, 416, 464, 480]⟩,
  ⟨(2859,2866),[401, 424, 465, 488]⟩,
  ⟨(3044,3062),[20, 34, 84, 98]⟩,
  ⟨(3044,3063),[19, 26, 37, 44, 83, 90, 101, 108]⟩,
  ⟨(3068,3086),[29, 43, 93, 107]⟩,
  ⟨(3153,3154),[405, 426, 469, 490]⟩,
  ⟨(3176,3178),[402, 420, 466, 484]⟩,
  ⟨(3356,3379),[23, 24, 33, 46, 87, 88, 97, 110]⟩,
  ⟨(3356,3380),[22, 25, 31, 38, 41, 47, 86, 89, 95, 102, 105, 111]⟩,
  ⟨(3380,3403),[30, 39, 94, 103]⟩,
  ⟨(3411,3424),[148, 162, 212, 226, 276, 290, 340, 354]⟩,
  ⟨(3411,3425),[147, 154, 165, 172, 211, 218, 229, 236, 275, 282, 293, 300, 339, 346, 357, 364]⟩,
  ⟨(3435,3448),[157, 171, 221, 235, 285, 299, 349, 363]⟩,
  ⟨(3723,3741),[151, 152, 161, 174, 215, 216, 225, 238, 279, 280, 289, 302, 343, 344, 353, 366]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x51100270000000005110027000100005d3725bf000100005d3725bf000100005d3725bf000100005d3725bf00010000dff7e7ff0001bf7fdff7e7fffffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3723,3742),[150, 153, 159, 166, 169, 175, 214, 217, 223, 230, 233, 239, 278, 281, 287, 294, 297, 303, 342, 345, 351, 358, 361, 367]⟩,
  ⟨(3747,3765),[158, 167, 222, 231, 286, 295, 350, 359]⟩,
  ⟨(3778,3786),[404, 418, 468, 482]⟩,
  ⟨(3778,3787),[403, 410, 421, 428, 467, 474, 485, 492]⟩,
  ⟨(3802,3810),[413, 427, 477, 491]⟩,
  ⟨(4090,4103),[407, 408, 417, 430, 471, 472, 481, 494]⟩,
  ⟨(4090,4104),[406, 409, 415, 422, 425, 431, 470, 473, 479, 486, 489, 495]⟩,
  ⟨(4114,4127),[414, 423, 478, 487]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x51100270000000005110027000100005d3725bf000100005d3725bf000100005d3725bf000100005d3725bf00010000dff7e7ff0001bf7fdff7e7fffffe = some 0xdff7e7ff00000000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff0001bf7fdff7e7fffffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xdff7e7ff00000000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff00010000dff7e7ff0001bf7fdff7e7fffffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3102
