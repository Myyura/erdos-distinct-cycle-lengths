module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis00

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3105
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(349, 354), (349, 354), (212, 226), (372, 376), (289, 293), (289, 293), (289, 293), (289, 293), (360, 364), (384, 364), (372, 364), (289, 293), (289, 293), (289, 293), (289, 293), (289, 293), (289, 293), (289, 293), (289, 293), (212, 226), (360, 364), (236, 202)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data0.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1092,1104),[2]⟩,
  ⟨(1156,1180),[7]⟩,
  ⟨(1156,1192),[4]⟩,
  ⟨(1445,1465),[24, 48, 72, 96, 432, 456]⟩,
  ⟨(1520,1564),[5]⟩,
  ⟨(1532,1576),[1]⟩,
  ⟨(1540,1556),[6]⟩,
  ⟨(1565,1587),[8, 32]⟩,
  ⟨(1734,1758),[40, 120, 384, 464]⟩,
  ⟨(1854,1880),[16, 64]⟩,
  ⟨(1896,1912),[3]⟩,
  ⟨(1960,1973),[128, 144, 256, 320]⟩,
  ⟨(2025,2048),[129, 145, 257, 321]⟩,
  ⟨(2249,2266),[136, 176, 288, 328]⟩,
  ⟨(2312,2344),[80, 424, 504]⟩,
  ⟨(2318,2337),[137, 177, 289, 329]⟩,
  ⟨(2372,2413),[132, 148, 260, 324]⟩,
  ⟨(2384,2389),[131, 147, 259, 323]⟩,
  ⟨(2396,2401),[135, 151, 263, 327]⟩,
  ⟨(2432,2466),[56, 104, 400, 448]⟩,
  ⟨(2601,2637),[408, 480]⟩,
  ⟨(2661,2706),[140, 180, 292, 332]⟩,
  ⟨(2673,2682),[139, 179, 291, 331]⟩,
  ⟨(2685,2694),[143, 183, 295, 335]⟩,
  ⟨(2721,2759),[88, 112, 392, 416, 472, 496]⟩,
  ⟨(2756,2777),[134, 150, 262, 326]⟩,
  ⟨(2765,2780),[133, 149, 261, 325]⟩,
  ⟨(2827,2852),[152, 160, 200, 240, 264, 304, 344, 352]⟩,
  ⟨(2904,2915),[153, 161, 201, 241, 265, 305, 345, 353]⟩,
  ⟨(3045,3070),[142, 182, 294, 334]⟩,
  ⟨(3058,3069),[141, 181, 293, 333]⟩,
  ⟨(3116,3145),[168, 184, 192, 208, 232, 248, 272, 296, 312, 336, 360, 376]⟩,
  ⟨(3197,3204),[169, 185, 193, 209, 233, 249, 273, 297, 313, 337, 361, 377]⟩,
  ⟨(3239,3292),[156, 164, 204, 244, 268, 308, 348, 356]⟩,
  ⟨(3251,3268),[155, 163, 203, 243, 267, 307, 347, 355]⟩,
  ⟨(3263,3280),[159, 167, 207, 247, 271, 311, 351, 359]⟩,
  ⟨(3528,3585),[172, 188, 196, 212, 236, 252, 276, 300, 316, 340, 364, 380]⟩,
  ⟨(3540,3561),[171, 187, 195, 211, 235, 251, 275, 299, 315, 339, 363, 379]⟩,
  ⟨(3552,3573),[175, 191, 199, 215, 239, 255, 279, 303, 319, 343, 367, 383]⟩,
  ⟨(3623,3656),[158, 166, 206, 246, 270, 310, 350, 358]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x10100010101010100010101010101019b009bdbdb9bfbfb9bdb9bfb009bdbfb9bdb9b00009bdb9b9bfb9bdbdbfbfbfb010101010101010101010101010101fe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3644,3647),[157, 165, 205, 245, 269, 309, 349, 357]⟩,
  ⟨(3912,3949),[174, 190, 198, 214, 238, 254, 278, 302, 318, 342, 366, 382]⟩,
  ⟨(3936,3937),[173, 189, 197, 213, 237, 253, 277, 301, 317, 341, 365, 381]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x10100010101010100010101010101019b009bdbdb9bfbfb9bdb9bfb009bdbfb9bdb9b00009bdb9b9bfb9bdbdbfbfbfb010101010101010101010101010101fe = some 0x1010001010101010001010101010101fb00fbfbfbfbfbfbfbfbfbfb00fbfbfbfbfbfb0000fbfbfbfbfbfbfbfbfbfbfb010101010101010101010101010101fe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x1010001010101010001010101010101fb00fbfbfbfbfbfbfbfbfbfb00fbfbfbfbfbfb0000fbfbfbfbfbfbfbfbfbfbfb010101010101010101010101010101fe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3105
