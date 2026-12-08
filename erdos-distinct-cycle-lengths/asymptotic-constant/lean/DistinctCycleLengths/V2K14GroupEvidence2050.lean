module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2050
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 297), (301, 297), (246, 244), (301, 297), (278, 281), (301, 297), (275, 279), (275, 279), (301, 297), (246, 244), (246, 244), (277, 274), (275, 279), (275, 279), (275, 279), (301, 297), (278, 281), (278, 281), (275, 279), (275, 279), (275, 279), (275, 279), (293, 295), (275, 279)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data58.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1116),[4, 33]⟩,
  ⟨(1120,1127),[2]⟩,
  ⟨(1156,1158),[64, 128, 448]⟩,
  ⟨(1393,1411),[31]⟩,
  ⟨(1640,1644),[16, 264]⟩,
  ⟨(1670,1685),[6, 35]⟩,
  ⟨(1750,1760),[192, 320, 384]⟩,
  ⟨(1782,1806),[256]⟩,
  ⟨(1914,1921),[32]⟩,
  ⟨(1927,1948),[25, 29, 56, 60]⟩,
  ⟨(1943,1969),[27, 62]⟩,
  ⟨(2194,2198),[20, 24, 297]⟩,
  ⟨(2200,2202),[136, 144, 200, 328, 336, 464]⟩,
  ⟨(2220,2243),[39]⟩,
  ⟨(2234,2246),[8, 272]⟩,
  ⟨(2471,2472),[1, 9, 36, 40, 304, 308]⟩,
  ⟨(2476,2477),[96, 160, 224]⟩,
  ⟨(2487,2493),[3, 7, 11, 15, 34, 38, 279, 310]⟩,
  ⟨(2493,2527),[58]⟩,
  ⟨(2508,2523),[288]⟩,
  ⟨(2744,2756),[28, 57]⟩,
  ⟨(2750,2760),[88, 148, 152, 169, 216, 233, 340, 361, 468]⟩,
  ⟨(2764,2767),[22, 299]⟩,
  ⟨(2792,2796),[41, 276, 280]⟩,
  ⟨(2796,2802),[72, 208, 400, 456]⟩,
  ⟨(3021,3030),[5, 13, 44, 273, 277]⟩,
  ⟨(3027,3034),[65, 100, 129, 137, 164, 168, 176, 180, 193, 228, 240, 244, 329, 360, 368, 372, 457, 488]⟩,
  ⟨(3037,3051),[42, 46, 275, 306]⟩,
  ⟨(3043,3055),[67, 71, 98, 102, 131, 135, 139, 143, 151, 162, 166, 182, 195, 199, 215, 226, 230, 246, 331, 335, 343, 374, 459, 463]⟩,
  ⟨(3066,3073),[48, 52, 257, 265, 292, 296]⟩,
  ⟨(3070,3079),[352, 416]⟩,
  ⟨(3087,3089),[23, 54, 259, 263, 267, 271, 290, 294]⟩,
  ⟨(3294,3314),[61]⟩,
  ⟨(3300,3318),[92, 121, 156, 185, 220, 249]⟩,
  ⟨(3314,3325),[30, 55, 59, 303]⟩,
  ⟨(3320,3329),[150, 171, 235, 342, 363, 470]⟩,
  ⟨(3346,3350),[284, 313]⟩,
  ⟨(3352,3354),[105, 212, 344, 404, 408, 489]⟩,
  ⟨(3361,3366),[43, 278]⟩,
  ⟨(3577,3592),[69, 133, 141, 145, 149, 172, 197, 209, 213, 333, 337, 341, 364, 461, 492]⟩,
  ⟨(3593,3613),[147, 170, 174, 178, 211, 242, 339, 362, 366, 370, 490, 494]⟩,
  ⟨(3623,3624),[17, 21, 261, 269, 300]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x57000051ab01000000010111000100555f0101fbab0102559b5511fbabab02550a5511bb01ab02555f5511fbabab02000255110001ab7fd15fdffbf3abfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3628,3629),[112, 116, 201, 232, 321, 356, 385, 393, 420, 424, 496, 500]⟩,
  ⟨(3639,3645),[19, 50, 298, 302]⟩,
  ⟨(3645,3649),[87, 118, 203, 207, 323, 327, 354, 358, 387, 391, 395, 399, 418, 422, 471, 502]⟩,
  ⟨(3850,3876),[125, 189, 253]⟩,
  ⟨(3870,3887),[94, 123, 158, 175, 183, 187, 222, 239, 251, 367, 375, 503]⟩,
  ⟨(3896,3908),[317]⟩,
  ⟨(3902,3912),[348, 377, 412, 441]⟩,
  ⟨(3916,3919),[47, 286, 311, 315]⟩,
  ⟨(3922,3923),[107, 214, 406, 491]⟩,
  ⟨(4179,4186),[81, 85, 205, 236, 325, 389, 397, 428, 465, 469]⟩,
  ⟨(4195,4207),[83, 114, 234, 238, 426, 430, 467, 498]⟩,
  ⟨(4452,4470),[381, 445]⟩,
  ⟨(4472,4481),[111, 247, 350, 379, 414, 439, 443, 495]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x57000051ab01000000010111000100555f0101fbab0102559b5511fbabab02550a5511bb01ab02555f5511fbabab02000255110001ab7fd15fdffbf3abfe = some 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2050
