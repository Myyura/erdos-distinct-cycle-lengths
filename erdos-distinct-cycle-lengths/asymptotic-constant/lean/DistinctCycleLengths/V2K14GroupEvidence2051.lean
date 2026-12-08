module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2051
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(308, 309), (308, 309), (231, 230), (308, 309), (284, 285), (308, 309), (272, 273), (272, 273), (308, 309), (231, 230), (231, 230), (247, 246), (300, 300), (272, 273), (300, 300), (308, 309), (284, 285), (284, 285), (272, 273), (272, 273), (272, 273), (300, 300), (264, 267), (300, 300)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data58.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1111,1113),[2]⟩,
  ⟨(1144,1146),[4, 33]⟩,
  ⟨(1184,1188),[64, 128, 448]⟩,
  ⟨(1408,1413),[31]⟩,
  ⟨(1622,1624),[16, 264]⟩,
  ⟨(1655,1659),[6, 35]⟩,
  ⟨(1800,1806),[192, 320, 384]⟩,
  ⟨(1848,1854),[256]⟩,
  ⟨(1869,1870),[32]⟩,
  ⟨(1879,1884),[56]⟩,
  ⟨(1935,1938),[25, 60]⟩,
  ⟨(1952,1959),[27, 62]⟩,
  ⟨(1991,1992),[29]⟩,
  ⟨(2166,2170),[24]⟩,
  ⟨(2190,2194),[136, 144, 200, 328, 336, 464]⟩,
  ⟨(2199,2205),[39]⟩,
  ⟨(2222,2224),[20, 297]⟩,
  ⟨(2238,2242),[8, 272]⟩,
  ⟨(2413,2416),[40, 304]⟩,
  ⟨(2437,2440),[96, 160, 224]⟩,
  ⟨(2469,2470),[1, 9, 36, 308]⟩,
  ⟨(2485,2488),[288]⟩,
  ⟨(2486,2491),[3, 7, 11, 15, 34, 38, 279, 310]⟩,
  ⟨(2496,2505),[58]⟩,
  ⟨(2733,2737),[22, 299]⟩,
  ⟨(2734,2740),[88, 152, 216]⟩,
  ⟨(2766,2770),[28, 57]⟩,
  ⟨(2782,2788),[280]⟩,
  ⟨(2790,2794),[148, 169, 233, 340, 361, 468]⟩,
  ⟨(2806,2812),[72, 208, 400, 456]⟩,
  ⟨(2838,2842),[41, 276]⟩,
  ⟨(2981,2986),[168, 176, 240, 360, 368, 488]⟩,
  ⟨(3013,3016),[44, 273]⟩,
  ⟨(3029,3034),[48, 296]⟩,
  ⟨(3030,3037),[42, 46, 275, 306]⟩,
  ⟨(3037,3040),[65, 100, 129, 137, 164, 180, 193, 228, 244, 329, 372, 457]⟩,
  ⟨(3053,3058),[352, 416]⟩,
  ⟨(3054,3061),[67, 71, 98, 102, 131, 135, 139, 143, 151, 162, 166, 182, 195, 199, 215, 226, 230, 246, 331, 335, 343, 374, 459, 463]⟩,
  ⟨(3069,3070),[5, 13, 277]⟩,
  ⟨(3085,3088),[52, 257, 265, 292]⟩,
  ⟨(3102,3109),[23, 54, 259, 263, 267, 271, 290, 294]⟩,
  ⟨(3277,3283),[30, 55, 59, 303]⟩,
  ⟨(3301,3307),[150, 171, 235, 342, 363, 470]⟩,
  ⟨(3334,3340),[92, 121, 156, 185, 220, 249]⟩,
  ⟨(3349,3355),[43, 278]⟩,
  ⟨(3350,3358),[344, 408]⟩,
  ⟨(3366,3370),[61]⟩,
  ⟨(3382,3388),[284, 313]⟩,
  ⟨(3406,3412),[105, 212, 404, 489]⟩,
  ⟨(3581,3586),[145, 172, 209, 337, 364, 492]⟩,
  ⟨(3597,3604),[112, 232, 424, 496]⟩,
  ⟨(3598,3607),[147, 170, 174, 178, 211, 242, 339, 362, 366, 370, 490, 494]⟩,
  ⟨(3629,3634),[17, 300]⟩,
  ⟨(3637,3640),[69, 133, 141, 149, 197, 213, 333, 341, 461]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x157000051ab01000001010111000100555f0101fbab0102559b5511fb8b8b02550b5511bb01ab02555f5511fbabab02010255110001ab7fd15fdffbd3abfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3646,3655),[19, 50, 298, 302]⟩,
  ⟨(3653,3658),[116, 201, 321, 356, 385, 393, 420, 500]⟩,
  ⟨(3670,3679),[87, 118, 203, 207, 323, 327, 354, 358, 387, 391, 395, 399, 418, 422, 471, 502]⟩,
  ⟨(3685,3688),[21, 261, 269]⟩,
  ⟨(3845,3853),[94, 123, 158, 175, 183, 187, 222, 239, 251, 367, 375, 503]⟩,
  ⟨(3893,3901),[47, 286, 311, 315]⟩,
  ⟨(3917,3925),[107, 214, 406, 491]⟩,
  ⟨(3934,3940),[125, 189, 253]⟩,
  ⟨(3950,3958),[348, 377, 412, 441]⟩,
  ⟨(3982,3988),[317]⟩,
  ⟨(4197,4204),[81, 236, 428, 465]⟩,
  ⟨(4214,4225),[83, 114, 234, 238, 426, 430, 467, 498]⟩,
  ⟨(4253,4258),[85, 205, 325, 389, 397, 469]⟩,
  ⟨(4461,4471),[111, 247, 350, 379, 414, 439, 443, 495]⟩,
  ⟨(4550,4558),[381, 445]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x157000051ab01000001010111000100555f0101fbab0102559b5511fb8b8b02550b5511bb01ab02555f5511fbabab02010255110001ab7fd15fdffbd3abfe = some 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2051
