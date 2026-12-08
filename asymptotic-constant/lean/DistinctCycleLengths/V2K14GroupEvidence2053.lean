module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2053
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(286, 287), (286, 287), (246, 244), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (246, 244), (244, 244), (265, 264), (288, 288), (286, 287), (288, 288), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (286, 287), (288, 288), (276, 279), (288, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data58.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1117,1119),[2]⟩,
  ⟨(1144,1148),[64, 128, 448]⟩,
  ⟨(1148,1150),[4, 33]⟩,
  ⟨(1424,1429),[31]⟩,
  ⟨(1634,1636),[16, 264]⟩,
  ⟨(1689,1693),[6, 35]⟩,
  ⟨(1716,1722),[192, 256, 320, 384]⟩,
  ⟨(1900,1901),[32]⟩,
  ⟨(1981,1986),[56]⟩,
  ⟨(1985,1988),[25, 60]⟩,
  ⟨(1989,1990),[29]⟩,
  ⟨(1996,2003),[27, 62]⟩,
  ⟨(2206,2210),[8, 136, 144, 200, 272, 328, 336, 464]⟩,
  ⟨(2208,2210),[24]⟩,
  ⟨(2210,2212),[20, 297]⟩,
  ⟨(2261,2267),[39]⟩,
  ⟨(2471,2474),[40, 304]⟩,
  ⟨(2473,2474),[96, 160, 224, 288]⟩,
  ⟨(2475,2476),[9, 308]⟩,
  ⟨(2476,2477),[1, 36]⟩,
  ⟨(2486,2491),[11, 15, 279, 310]⟩,
  ⟨(2488,2491),[3, 7, 34, 38]⟩,
  ⟨(2568,2577),[58]⟩,
  ⟨(2751,2755),[22, 299]⟩,
  ⟨(2778,2784),[72, 208, 400, 456]⟩,
  ⟨(2780,2784),[88, 152, 216, 280]⟩,
  ⟨(2782,2786),[41, 148, 169, 233, 276, 340, 361, 468]⟩,
  ⟨(2784,2786),[28, 57]⟩,
  ⟨(3043,3048),[48, 168, 176, 240, 296, 360, 368, 488]⟩,
  ⟨(3045,3048),[352, 416]⟩,
  ⟨(3047,3050),[44, 52, 137, 180, 244, 265, 273, 329, 372, 457]⟩,
  ⟨(3049,3050),[65, 100, 129, 164, 193, 228, 257, 292]⟩,
  ⟨(3051,3052),[13, 277]⟩,
  ⟨(3052,3053),[5]⟩,
  ⟨(3058,3065),[23, 42, 46, 54, 139, 143, 151, 182, 215, 246, 267, 271, 275, 306, 331, 335, 343, 374, 459, 463]⟩,
  ⟨(3060,3065),[67, 71, 98, 102, 131, 135, 162, 166, 195, 199, 226, 230, 259, 263, 290, 294]⟩,
  ⟨(3323,3329),[43, 55, 150, 171, 235, 278, 303, 342, 363, 470]⟩,
  ⟨(3325,3329),[30, 59]⟩,
  ⟨(3352,3358),[344, 408]⟩,
  ⟨(3354,3360),[105, 212, 404, 489]⟩,
  ⟨(3356,3360),[92, 121, 156, 185, 220, 249, 284, 313]⟩,
  ⟨(3360,3362),[61]⟩,
  ⟨(3615,3622),[112, 232, 424, 496]⟩,
  ⟨(3619,3624),[17, 116, 145, 172, 201, 209, 300, 337, 364, 393, 492, 500]⟩,
  ⟨(3621,3624),[321, 356, 385, 420]⟩,
  ⟨(3623,3626),[21, 141, 149, 213, 269, 333, 341, 461]⟩,
  ⟨(3625,3626),[69, 133, 197, 261]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1113000051ab01000001110111020300511b1101f3ab0302559b5511fbabab02510b5511b303ab02511b5511f3abab02110255110001ab7fd15fdffbf3abfe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3630,3639),[19, 50, 87, 118, 147, 170, 174, 178, 203, 207, 211, 242, 298, 302, 339, 362, 366, 370, 395, 399, 471, 490, 494, 502]⟩,
  ⟨(3632,3639),[323, 327, 354, 358, 387, 391, 418, 422]⟩,
  ⟨(3895,3903),[47, 107, 175, 183, 214, 239, 311, 367, 375, 406, 491, 503]⟩,
  ⟨(3897,3903),[94, 123, 158, 187, 222, 251, 286, 315]⟩,
  ⟨(3928,3934),[348, 377, 412, 441]⟩,
  ⟨(3932,3936),[125, 189, 253, 317]⟩,
  ⟨(4191,4198),[81, 236, 428, 465]⟩,
  ⟨(4195,4200),[85, 205, 397, 469]⟩,
  ⟨(4197,4200),[325, 389]⟩,
  ⟨(4202,4213),[83, 114, 234, 238, 426, 430, 467, 498]⟩,
  ⟨(4467,4477),[111, 247, 439, 495]⟩,
  ⟨(4469,4477),[350, 379, 414, 443]⟩,
  ⟨(4504,4510),[381, 445]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1113000051ab01000001110111020300511b1101f3ab0302559b5511fbabab02510b5511b303ab02511b5511f3abab02110255110001ab7fd15fdffbf3abfe = some 0xd5df0000fbab012a8055555151aaab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2ad5df5551fbabab2a558a5551aa01ab7fd5dfdffbfbabfe := by decide +kernel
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2053
