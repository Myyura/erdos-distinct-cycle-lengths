module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2293
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 271), (294, 295), (270, 271), (270, 271), (294, 295), (270, 271), (294, 295), (270, 271), (270, 271), (294, 295), (294, 295), (270, 271), (270, 271), (294, 295), (270, 271), (270, 271), (270, 271), (294, 295), (294, 295), (270, 271), (270, 271), (270, 271), (270, 271), (270, 271)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data56.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1132),[1, 2, 8, 32, 64, 228]⟩,
  ⟨(1644,1650),[4, 16, 267, 400]⟩,
  ⟨(1668,1674),[3, 9, 164, 196]⟩,
  ⟨(2184,2192),[12, 48, 331, 402]⟩,
  ⟨(2208,2216),[11, 132]⟩,
  ⟨(2232,2240),[17, 18, 19, 24, 25, 27, 36, 68, 128, 160, 192, 224, 256, 258, 259, 264, 265, 266, 276, 308, 340, 372, 432, 464]⟩,
  ⟨(2256,2264),[272]⟩,
  ⟨(2724,2734),[13, 212, 403, 431]⟩,
  ⟨(2748,2758),[20, 28, 29, 31, 52, 60, 61, 63, 144, 152, 153, 155, 208, 216, 217, 219, 260, 262, 263, 271, 324, 326, 327, 335, 384, 386, 387, 395, 416, 418, 419, 427]⟩,
  ⟨(2772,2782),[44, 49, 50, 51, 56, 57, 59, 76, 136, 168, 200, 232, 278, 310, 320, 322, 323, 328, 329, 330, 342, 374, 434, 466]⟩,
  ⟨(2796,2806),[274, 280, 304, 336]⟩,
  ⟨(2820,2830),[26, 100, 257, 496]⟩,
  ⟨(3264,3276),[15, 148, 399, 411]⟩,
  ⟨(3312,3324),[45, 77, 137, 169, 201, 213, 214, 215, 220, 221, 223, 233, 279, 311, 343, 375, 420, 422, 423, 428, 429, 430, 435, 467]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10000000d0000000df8dd080d880d00d0000000d18fdd00d1000001d58fdf00000311bbf10311000003110b1103110000001000003011bb1f3011bf1fbb1e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3336,3348),[21, 22, 23, 30, 53, 54, 55, 62, 84, 92, 93, 95, 116, 124, 125, 127, 145, 146, 147, 154, 176, 184, 185, 187, 209, 210, 211, 218, 240, 248, 249, 251, 261, 268, 269, 270, 275, 281, 282, 292, 294, 295, 303, 306, 312, 325, 332, 333, 334, 338, 344, 356, 358, 359, 367, 368, 385, 392, 393, 394, 417, 424, 425, 426, 436, 448, 450, 451, 459, 468, 480, 482, 483, 491]⟩,
  ⟨(3360,3372),[58, 108, 321, 498]⟩,
  ⟨(3852,3866),[47, 79, 139, 149, 150, 151, 156, 157, 159, 171, 203, 235, 287, 319, 351, 383, 388, 390, 391, 396, 397, 398, 443, 475]⟩,
  ⟨(3876,3890),[307, 313, 314, 339, 345, 346, 370, 376, 438, 444, 470, 476]⟩,
  ⟨(3900,3914),[109, 222, 421, 499]⟩,
  ⟨(3924,3938),[85, 86, 87, 94, 117, 118, 119, 126, 177, 178, 179, 186, 241, 242, 243, 250, 293, 300, 301, 302, 357, 364, 365, 366, 449, 456, 457, 458, 481, 488, 489, 490]⟩,
  ⟨(4320,4336),[415]⟩,
  ⟨(4416,4432),[371, 377, 378, 439, 445, 446, 471, 477, 478]⟩,
  ⟨(4440,4456),[111, 158, 389, 507]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x10000000d0000000df8dd080d880d00d0000000d18fdd00d1000001d58fdf00000311bbf10311000003110b1103110000001000003011bb1f3011bf1fbb1e = some 0x80d0f0f78dd0f0f78ddffff880dffff87ddf0f087ddffff87ddf0f087ddffff0f0f0b11ffff0b110f0f0b11ffff0b11f0f0b010f0f0b011ffffb011ffffbb1e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x80d0f0f78dd0f0f78ddffff880dffff87ddf0f087ddffff87ddf0f087ddffff0f0f0b11ffff0b110f0f0b11ffff0b11f0f0b010f0f0b011ffffb011ffffbb1e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2293
