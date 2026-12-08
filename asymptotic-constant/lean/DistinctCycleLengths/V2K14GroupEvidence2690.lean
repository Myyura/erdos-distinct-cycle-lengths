module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis23

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2690
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(283, 280), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (275, 277), (283, 280), (283, 280), (283, 280), (283, 280), (283, 280), (283, 280), (275, 277), (275, 277), (283, 280)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data93.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1116),[15, 24, 32, 48, 65, 192, 256, 384]⟩,
  ⟨(1666,1668),[16, 23, 40, 78, 128, 129, 288, 320]⟩,
  ⟨(2200,2216),[2, 4]⟩,
  ⟨(2216,2222),[8, 39, 64, 86, 142, 160, 257, 272]⟩,
  ⟨(2766,2776),[1, 3, 5, 7, 10, 11, 12, 13, 18, 19, 20, 21, 26, 28, 34, 35, 36, 37, 42, 44, 50, 52, 66, 67, 68, 69, 74, 76, 82, 84, 96, 98, 100, 102, 130, 131, 132, 133, 138, 140, 144, 146, 148, 150, 162, 164, 194, 196, 258, 259, 260, 261, 264, 266, 268, 270, 274, 276, 290, 292, 322, 324, 386, 388]⟩,
  ⟨(3316,3330),[14, 33, 70, 80, 136, 166, 263, 278]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x15000000000000001500000015005555bf0000000000000015000000550055553f000000550055547f001515bf15bdfdbe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3332,3336),[27, 29, 43, 45, 51, 53, 58, 59, 60, 61, 75, 77, 83, 85, 90, 91, 92, 93, 99, 101, 106, 107, 108, 109, 114, 115, 116, 117, 122, 124, 139, 141, 147, 149, 154, 155, 156, 157, 163, 165, 170, 171, 172, 173, 178, 179, 180, 181, 186, 188, 195, 197, 202, 203, 204, 205, 210, 211, 212, 213, 218, 220, 226, 227, 228, 229, 234, 236, 242, 244, 267, 269, 275, 277, 282, 283, 284, 285, 291, 293, 298, 299, 300, 301, 306, 307, 308, 309, 314, 316, 323, 325, 330, 331, 332, 333, 338, 339, 340, 341, 346, 348, 354, 355, 356, 357, 362, 364, 370, 372, 387, 389, 394, 395, 396, 397, 402, 403, 404, 405, 410, 412, 418, 419, 420, 421, 426, 428, 434, 436, 450, 451, 452, 453, 458, 460, 466, 468, 482, 484]⟩,
  ⟨(3866,3884),[17, 22, 46, 72, 134, 135, 294, 326]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x15000000000000001500000015005555bf0000000000000015000000550055553f000000550055547f001515bf15bdfdbe = some 0x140014143c0014143c143c3c3d0014143c143c3c7d143c3c7d3c7d7dbf0014143c143c3c3d143c3c7d3c7d7dff143c3c7d3c7d7d7f3c3d7dbf3dfffdbe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part2 : List BandGroup := [
  ⟨(3896,3898),[123, 125, 187, 189, 219, 221, 235, 237, 243, 245, 250, 251, 252, 253, 315, 317, 347, 349, 363, 365, 371, 373, 378, 379, 380, 381, 411, 413, 427, 429, 435, 437, 442, 443, 444, 445, 459, 461, 467, 469, 474, 475, 476, 477, 483, 485, 490, 491, 492, 493, 498, 499, 500, 501, 506, 508]⟩,
  ⟨(4416,4438),[9, 30, 38, 54, 71, 198, 262, 390]⟩,
  ⟨(4456,4464),[507, 509]⟩]
theorem mark2 : marks (part2.flatMap BandGroup.indices) 0x140014143c0014143c143c3c3d0014143c143c3c7d143c3c7d3c7d7dbf0014143c143c3c3d143c3c7d3c7d7dff143c3c7d3c7d7d7f3c3d7dbf3dfffdbe = some 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c7d3c3c3c3c3c3c3c7d3c3c3c7d3c7d7dff3c3c3c3c3c3c3c7d3c3c3c7d3c7d7dff3c3c3c7d3c7d7dff3c7d7dff7dffffbe := by decide +kernel
theorem ends2 : part2.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict2 : part2.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1 ++ part2
def tape : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c7d3c3c3c3c3c3c3c7d3c3c3c7d3c7d7dff3c3c3c3c3c3c3c7d3c3c3c7d3c7d7dff3c3c3c7d3c7d7dff3c7d7dff7dffffbe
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2690
