module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2223
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 285), (284, 285), (250, 250), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (250, 250), (244, 244), (267, 267), (288, 288), (284, 285), (288, 288), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (284, 285), (288, 288), (270, 271), (288, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data58.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1113,1114),[2]⟩,
  ⟨(1136,1140),[64, 128, 448]⟩,
  ⟨(1144,1146),[4, 33]⟩,
  ⟨(1414,1417),[31]⟩,
  ⟨(1630,1634),[16, 264]⟩,
  ⟨(1681,1684),[6, 35]⟩,
  ⟨(1704,1710),[192, 256, 320, 384]⟩,
  ⟨(1903,1907),[32]⟩,
  ⟨(1971,1977),[56]⟩,
  ⟨(1979,1983),[25, 60]⟩,
  ⟨(1982,1987),[27, 62]⟩,
  ⟨(1987,1989),[29]⟩,
  ⟨(2198,2204),[8, 136, 144, 200, 272, 328, 336, 464]⟩,
  ⟨(2204,2210),[24]⟩,
  ⟨(2206,2210),[20, 297]⟩,
  ⟨(2249,2254),[39]⟩,
  ⟨(2465,2471),[40, 304]⟩,
  ⟨(2471,2477),[96, 160, 224, 288]⟩,
  ⟨(2473,2477),[9, 308]⟩,
  ⟨(2476,2481),[11, 15, 279, 310]⟩,
  ⟨(2479,2483),[1, 36]⟩,
  ⟨(2482,2487),[3, 7, 34, 38]⟩,
  ⟨(2550,2557),[58]⟩,
  ⟨(2743,2748),[22, 299]⟩,
  ⟨(2766,2774),[72, 208, 400, 456]⟩,
  ⟨(2772,2780),[88, 152, 216, 280]⟩,
  ⟨(2774,2780),[41, 148, 169, 233, 276, 340, 361, 468]⟩,
  ⟨(2780,2786),[28, 57]⟩,
  ⟨(3033,3041),[48, 168, 176, 240, 296, 360, 368, 488]⟩,
  ⟨(3039,3047),[352, 416]⟩,
  ⟨(3041,3047),[44, 52, 137, 180, 244, 265, 273, 329, 372, 457]⟩,
  ⟨(3044,3051),[23, 42, 46, 54, 139, 143, 151, 182, 215, 246, 267, 271, 275, 306, 331, 335, 343, 374, 459, 463]⟩,
  ⟨(3047,3053),[65, 100, 129, 164, 193, 228, 257, 292]⟩,
  ⟨(3049,3053),[13, 277]⟩,
  ⟨(3050,3057),[67, 71, 98, 102, 131, 135, 162, 166, 195, 199, 226, 230, 259, 263, 290, 294]⟩,
  ⟨(3055,3059),[5]⟩,
  ⟨(3311,3318),[43, 55, 150, 171, 235, 278, 303, 342, 363, 470]⟩,
  ⟨(3317,3324),[30, 59]⟩,
  ⟨(3340,3350),[344, 408]⟩,
  ⟨(3342,3350),[105, 212, 404, 489]⟩,
  ⟨(3348,3356),[92, 121, 156, 185, 220, 249, 284, 313]⟩,
  ⟨(3356,3362),[61]⟩,
  ⟨(3601,3611),[112, 232, 424, 496]⟩,
  ⟨(3609,3617),[17, 116, 145, 172, 201, 209, 300, 337, 364, 393, 492, 500]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x11130000518b01000001010111020100511b0101d38b0102559b5511fb8b8b02510b551193038b02511b5511d38b8b021102551100018b7fd15fdffbd3abfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3612,3621),[19, 50, 87, 118, 147, 170, 174, 178, 203, 207, 211, 242, 298, 302, 339, 362, 366, 370, 395, 399, 471, 490, 494, 502]⟩,
  ⟨(3615,3623),[321, 356, 385, 420]⟩,
  ⟨(3617,3623),[21, 141, 149, 213, 269, 333, 341, 461]⟩,
  ⟨(3618,3627),[323, 327, 354, 358, 387, 391, 418, 422]⟩,
  ⟨(3623,3629),[69, 133, 197, 261]⟩,
  ⟨(3879,3888),[47, 107, 175, 183, 214, 239, 311, 367, 375, 406, 491, 503]⟩,
  ⟨(3885,3894),[94, 123, 158, 187, 222, 251, 286, 315]⟩,
  ⟨(3916,3926),[348, 377, 412, 441]⟩,
  ⟨(3924,3932),[125, 189, 253, 317]⟩,
  ⟨(4177,4187),[81, 236, 428, 465]⟩,
  ⟨(4180,4191),[83, 114, 234, 238, 426, 430, 467, 498]⟩,
  ⟨(4185,4193),[85, 205, 397, 469]⟩,
  ⟨(4191,4199),[325, 389]⟩,
  ⟨(4447,4458),[111, 247, 439, 495]⟩,
  ⟨(4453,4464),[350, 379, 414, 443]⟩,
  ⟨(4492,4502),[381, 445]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x11130000518b01000001010111020100511b0101d38b0102559b5511fb8b8b02510b551193038b02511b5511d38b8b021102551100018b7fd15fdffbd3abfe = some 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2223
