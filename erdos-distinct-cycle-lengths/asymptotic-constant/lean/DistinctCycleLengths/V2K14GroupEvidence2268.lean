module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2268
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(285, 286), (285, 286), (248, 248), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (248, 248), (244, 244), (266, 266), (288, 288), (285, 286), (288, 288), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (288, 288), (273, 274), (288, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data58.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1115,1116),[2]⟩,
  ⟨(1140,1144),[64, 128, 448]⟩,
  ⟨(1146,1148),[4, 33]⟩,
  ⟨(1419,1422),[31]⟩,
  ⟨(1632,1636),[16, 264]⟩,
  ⟨(1685,1688),[6, 35]⟩,
  ⟨(1710,1716),[192, 256, 320, 384]⟩,
  ⟨(1902,1906),[32]⟩,
  ⟨(1976,1982),[56]⟩,
  ⟨(1982,1986),[25, 60]⟩,
  ⟨(1988,1990),[29]⟩,
  ⟨(1989,1994),[27, 62]⟩,
  ⟨(2202,2208),[8, 136, 144, 200, 272, 328, 336, 464]⟩,
  ⟨(2206,2212),[24]⟩,
  ⟨(2208,2212),[20, 297]⟩,
  ⟨(2255,2260),[39]⟩,
  ⟨(2468,2474),[40, 304]⟩,
  ⟨(2472,2478),[96, 160, 224, 288]⟩,
  ⟨(2474,2478),[9, 308]⟩,
  ⟨(2478,2482),[1, 36]⟩,
  ⟨(2481,2486),[11, 15, 279, 310]⟩,
  ⟨(2485,2490),[3, 7, 34, 38]⟩,
  ⟨(2559,2566),[58]⟩,
  ⟨(2747,2752),[22, 299]⟩,
  ⟨(2772,2780),[72, 208, 400, 456]⟩,
  ⟨(2776,2784),[88, 152, 216, 280]⟩,
  ⟨(2778,2784),[41, 148, 169, 233, 276, 340, 361, 468]⟩,
  ⟨(2782,2788),[28, 57]⟩,
  ⟨(3038,3046),[48, 168, 176, 240, 296, 360, 368, 488]⟩,
  ⟨(3042,3050),[352, 416]⟩,
  ⟨(3044,3050),[44, 52, 137, 180, 244, 265, 273, 329, 372, 457]⟩,
  ⟨(3048,3054),[65, 100, 129, 164, 193, 228, 257, 292]⟩,
  ⟨(3050,3054),[13, 277]⟩,
  ⟨(3051,3058),[23, 42, 46, 54, 139, 143, 151, 182, 215, 246, 267, 271, 275, 306, 331, 335, 343, 374, 459, 463]⟩,
  ⟨(3054,3058),[5]⟩,
  ⟨(3055,3062),[67, 71, 98, 102, 131, 135, 162, 166, 195, 199, 226, 230, 259, 263, 290, 294]⟩,
  ⟨(3317,3324),[43, 55, 150, 171, 235, 278, 303, 342, 363, 470]⟩,
  ⟨(3321,3328),[30, 59]⟩,
  ⟨(3346,3356),[344, 408]⟩,
  ⟨(3348,3356),[105, 212, 404, 489]⟩,
  ⟨(3352,3360),[92, 121, 156, 185, 220, 249, 284, 313]⟩,
  ⟨(3358,3364),[61]⟩,
  ⟨(3608,3618),[112, 232, 424, 496]⟩,
  ⟨(3614,3622),[17, 116, 145, 172, 201, 209, 300, 337, 364, 393, 492, 500]⟩,
  ⟨(3618,3626),[321, 356, 385, 420]⟩,
  ⟨(3620,3626),[21, 141, 149, 213, 269, 333, 341, 461]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1113000051ab01000001110111020300511b1101f3ab0302559b5511fbab8b02510b5511b3038b02511b5511f3ab8b021102551100018b7fd15fdffbf3abfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3621,3630),[19, 50, 87, 118, 147, 170, 174, 178, 203, 207, 211, 242, 298, 302, 339, 362, 366, 370, 395, 399, 471, 490, 494, 502]⟩,
  ⟨(3624,3630),[69, 133, 197, 261]⟩,
  ⟨(3625,3634),[323, 327, 354, 358, 387, 391, 418, 422]⟩,
  ⟨(3887,3896),[47, 107, 175, 183, 214, 239, 311, 367, 375, 406, 491, 503]⟩,
  ⟨(3891,3900),[94, 123, 158, 187, 222, 251, 286, 315]⟩,
  ⟨(3922,3932),[348, 377, 412, 441]⟩,
  ⟨(3928,3936),[125, 189, 253, 317]⟩,
  ⟨(4184,4194),[81, 236, 428, 465]⟩,
  ⟨(4190,4198),[85, 205, 397, 469]⟩,
  ⟨(4191,4202),[83, 114, 234, 238, 426, 430, 467, 498]⟩,
  ⟨(4194,4202),[325, 389]⟩,
  ⟨(4457,4468),[111, 247, 439, 495]⟩,
  ⟨(4461,4472),[350, 379, 414, 443]⟩,
  ⟨(4498,4508),[381, 445]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1113000051ab01000001110111020300511b1101f3ab0302559b5511fbab8b02510b5511b3038b02511b5511f3ab8b021102551100018b7fd15fdffbf3abfe = some 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2268
