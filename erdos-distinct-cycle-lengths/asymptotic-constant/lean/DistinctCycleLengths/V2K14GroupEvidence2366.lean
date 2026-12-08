module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis19

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2366
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 274), (277, 282), (277, 282), (277, 282), (277, 282), (277, 282), (277, 282), (277, 282), (277, 282), (277, 282), (281, 274), (277, 282), (277, 282), (281, 274), (277, 282), (277, 282), (281, 274), (281, 274), (277, 282), (277, 282), (281, 274), (277, 282), (281, 274), (281, 274)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data77.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1116),[2, 9, 64, 112, 128, 136]⟩,
  ⟨(1389,1402),[34, 277]⟩,
  ⟨(1670,1676),[8, 48, 129, 130]⟩,
  ⟨(1943,1966),[4, 32, 256, 284]⟩,
  ⟨(1950,1951),[18, 82, 98, 293, 341, 357]⟩,
  ⟨(2224,2232),[263]⟩,
  ⟨(2224,2240),[1, 10]⟩,
  ⟨(2497,2530),[116, 160, 320, 404]⟩,
  ⟨(2505,2514),[5, 6, 7, 12, 13, 14, 16, 80, 96, 132, 133, 134, 140, 257, 258, 259, 264, 265, 266, 300, 348, 364, 384, 385, 386, 392]⟩,
  ⟨(2778,2804),[3, 20, 21, 22, 28, 36, 37, 38, 44, 84, 85, 86, 92, 148, 164, 212, 272, 273, 274, 280, 288, 289, 290, 296, 352, 353, 354, 360, 400, 416, 480]⟩,
  ⟨(2786,2788),[261, 270, 327, 375]⟩,
  ⟨(3051,3094),[40, 52, 276, 304]⟩,
  ⟨(3059,3078),[117, 118, 119, 124, 125, 126, 144, 208, 224, 244, 245, 246, 252, 321, 322, 323, 328, 329, 330, 420, 448, 449, 450, 456, 468, 484]⟩,
  ⟨(3062,3067),[15, 135, 141, 142, 143, 267, 387, 393, 394, 395]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x11001001070000001100110f0f008011271020078f0001112711374faf1070000100110000000000110011f1f770f1000510750001001111751075f7fe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3340,3352),[23, 29, 30, 31, 39, 45, 46, 47, 87, 93, 94, 95, 100, 101, 102, 108, 149, 150, 151, 156, 157, 158, 165, 166, 167, 172, 173, 174, 213, 214, 215, 220, 221, 222, 228, 268, 275, 281, 282, 283, 291, 297, 298, 299, 325, 334, 336, 337, 338, 344, 355, 361, 362, 363, 373, 382, 389, 390, 401, 402, 403, 408, 409, 410, 417, 418, 419, 424, 425, 426, 464, 481, 482, 483, 488, 489, 490]⟩,
  ⟨(3605,3658),[33, 278]⟩,
  ⟨(3613,3642),[24, 53, 54, 55, 60, 61, 62, 88, 104, 180, 181, 182, 188, 292, 305, 306, 307, 312, 313, 314, 340, 356, 432, 433, 434, 440]⟩,
  ⟨(3621,3626),[127, 247, 253, 254, 255, 331, 451, 457, 458, 459]⟩,
  ⟨(3894,3916),[262, 269, 332, 380, 388, 396, 453, 454, 501, 502]⟩,
  ⟨(3900,3902),[103, 109, 110, 111, 159, 175, 223, 229, 230, 231, 236, 237, 238, 339, 345, 346, 347, 411, 427, 465, 466, 467, 472, 473, 474, 491]⟩,
  ⟨(4167,4206),[17, 81, 97, 294, 342, 358]⟩,
  ⟨(4175,4190),[63, 183, 189, 190, 191, 315, 435, 441, 442, 443]⟩,
  ⟨(4432,4512),[308]⟩,
  ⟨(4448,4464),[239, 475]⟩,
  ⟨(4448,4480),[326, 333, 374, 381, 452, 460, 500, 508]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x11001001070000001100110f0f008011271020078f0001112711374faf1070000100110000000000110011f1f770f1000510750001001111751075f7fe = some 0x10700f1f0f1f1f7f0f0f0f1f0f1f1f7f70e01f7f1f7f7fef0f1f1f7f1f7f7feff0f0f0f1f0f10000f0f0f0f1f0f1f1f7f0f1f1f7f1f70001f0f1f1f7f1f7f7fe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x10700f1f0f1f1f7f0f0f0f1f0f1f1f7f70e01f7f1f7f7fef0f1f1f7f1f7f7feff0f0f0f1f0f10000f0f0f0f1f0f1f1f7f0f1f1f7f1f70001f0f1f1f7f1f7f7fe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2366
