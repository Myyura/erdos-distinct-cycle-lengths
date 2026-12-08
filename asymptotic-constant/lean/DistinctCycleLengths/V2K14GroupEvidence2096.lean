module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2096
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 281), (280, 281), (260, 258), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (260, 258), (244, 244), (272, 271), (288, 288), (280, 281), (288, 288), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (288, 288), (256, 259), (288, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data58.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1106),[2]⟩,
  ⟨(1120,1124),[64, 128, 448]⟩,
  ⟨(1136,1138),[4, 33]⟩,
  ⟨(1392,1397),[31]⟩,
  ⟨(1624,1626),[16, 264]⟩,
  ⟨(1664,1668),[6, 35]⟩,
  ⟨(1680,1686),[192, 256, 320, 384]⟩,
  ⟨(1911,1912),[32]⟩,
  ⟨(1952,1957),[56]⟩,
  ⟨(1952,1959),[27, 62]⟩,
  ⟨(1968,1971),[25, 60]⟩,
  ⟨(1984,1985),[29]⟩,
  ⟨(2184,2188),[8, 136, 144, 200, 272, 328, 336, 464]⟩,
  ⟨(2200,2202),[20, 24, 297]⟩,
  ⟨(2224,2230),[39]⟩,
  ⟨(2456,2459),[40, 304]⟩,
  ⟨(2456,2461),[11, 15, 279, 310]⟩,
  ⟨(2472,2473),[9, 96, 160, 224, 288, 308]⟩,
  ⟨(2472,2475),[3, 7, 34, 38]⟩,
  ⟨(2487,2488),[1, 36]⟩,
  ⟨(2512,2521),[58]⟩,
  ⟨(2728,2732),[22, 299]⟩,
  ⟨(2744,2750),[72, 208, 400, 456]⟩,
  ⟨(2760,2764),[41, 88, 148, 152, 169, 216, 233, 276, 280, 340, 361, 468]⟩,
  ⟨(2776,2778),[28, 57]⟩,
  ⟨(3016,3021),[48, 168, 176, 240, 296, 360, 368, 488]⟩,
  ⟨(3016,3023),[23, 42, 46, 54, 139, 143, 151, 182, 215, 246, 267, 271, 275, 306, 331, 335, 343, 374, 459, 463]⟩,
  ⟨(3032,3035),[44, 52, 137, 180, 244, 265, 273, 329, 352, 372, 416, 457]⟩,
  ⟨(3032,3037),[67, 71, 98, 102, 131, 135, 162, 166, 195, 199, 226, 230, 259, 263, 290, 294]⟩,
  ⟨(3048,3049),[13, 65, 100, 129, 164, 193, 228, 257, 277, 292]⟩,
  ⟨(3063,3064),[5]⟩,
  ⟨(3288,3294),[43, 55, 150, 171, 235, 278, 303, 342, 363, 470]⟩,
  ⟨(3304,3308),[30, 59]⟩,
  ⟨(3320,3326),[105, 212, 344, 404, 408, 489]⟩,
  ⟨(3336,3340),[92, 121, 156, 185, 220, 249, 284, 313]⟩,
  ⟨(3352,3354),[61]⟩,
  ⟨(3576,3583),[112, 232, 424, 496]⟩,
  ⟨(3576,3585),[19, 50, 87, 118, 147, 170, 174, 178, 203, 207, 211, 242, 298, 302, 339, 362, 366, 370, 395, 399, 471, 490, 494, 502]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x41470000d18b01000001010111880100554f0101d98b010255cf5511fb8b8b02550b551199898b02554f5511d98b8b024102551180018b7fd55fdffbd9abfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3592,3597),[17, 116, 145, 172, 201, 209, 300, 337, 364, 393, 492, 500]⟩,
  ⟨(3592,3599),[323, 327, 354, 358, 387, 391, 418, 422]⟩,
  ⟨(3608,3611),[21, 141, 149, 213, 269, 321, 333, 341, 356, 385, 420, 461]⟩,
  ⟨(3624,3625),[69, 133, 197, 261]⟩,
  ⟨(3848,3856),[47, 107, 175, 183, 214, 239, 311, 367, 375, 406, 491, 503]⟩,
  ⟨(3864,3870),[94, 123, 158, 187, 222, 251, 286, 315]⟩,
  ⟨(3896,3902),[348, 377, 412, 441]⟩,
  ⟨(3912,3916),[125, 189, 253, 317]⟩,
  ⟨(4136,4147),[83, 114, 234, 238, 426, 430, 467, 498]⟩,
  ⟨(4152,4159),[81, 236, 428, 465]⟩,
  ⟨(4168,4173),[85, 205, 397, 469]⟩,
  ⟨(4184,4187),[325, 389]⟩,
  ⟨(4408,4418),[111, 247, 439, 495]⟩,
  ⟨(4424,4432),[350, 379, 414, 443]⟩,
  ⟨(4472,4478),[381, 445]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x41470000d18b01000001010111880100554f0101d98b010255cf5511fb8b8b02550b551199898b02554f5511d98b8b024102551180018b7fd55fdffbd9abfe = some 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2096
