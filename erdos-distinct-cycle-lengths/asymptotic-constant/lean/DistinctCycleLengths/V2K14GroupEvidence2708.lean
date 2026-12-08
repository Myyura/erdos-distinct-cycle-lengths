module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis22

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2708
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 269), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (285, 286), (269, 269), (285, 286), (269, 269), (269, 269), (285, 286), (269, 269), (269, 269), (269, 269), (269, 269)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data89.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1110),[8, 52, 64, 416]⟩,
  ⟨(1409,1413),[18, 129]⟩,
  ⟨(1678,1682),[1, 2, 9, 10, 65, 66, 68, 72, 264, 404]⟩,
  ⟨(1947,1951),[38, 181, 277, 289, 390, 434]⟩,
  ⟨(2216,2220),[15, 73, 74, 75, 263, 323]⟩,
  ⟨(2248,2254),[4, 5, 6, 112, 168, 256, 257, 258]⟩,
  ⟨(2517,2523),[29, 41, 86, 98, 142, 186, 197, 241, 282, 337, 393, 450]⟩,
  ⟨(2549,2557),[16, 20, 24, 32, 80, 128, 132, 136, 176, 192, 272, 384]⟩,
  ⟨(2786,2792),[7, 11, 13, 14, 59, 67, 69, 70, 77, 78, 167, 227, 259, 265, 266, 307, 321, 322, 329, 330]⟩,
  ⟨(2818,2826),[3, 12, 48, 49, 50, 156, 160, 161, 162, 320, 464]⟩,
  ⟨(3055,3061),[302, 357, 445, 502]⟩,
  ⟨(3087,3095),[21, 22, 23, 28, 33, 34, 35, 36, 40, 44, 84, 88, 89, 92, 96, 100, 104, 133, 134, 135, 140, 177, 178, 179, 180, 184, 188, 196, 200, 202, 204, 240, 244, 248, 273, 274, 275, 276, 280, 284, 288, 292, 296, 336, 340, 344, 352, 385, 386, 387, 388, 392, 396, 432, 436, 440, 448, 452, 456, 496]⟩,
  ⟨(3356,3364),[51, 57, 58, 71, 113, 114, 121, 122, 163, 169, 170, 215, 225, 226, 233, 234, 261, 262, 267, 269, 270, 325, 326, 411]⟩,
  ⟨(3388,3398),[56, 148, 149, 150, 224, 400, 401, 402]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x41000000010115211500010817135f000000210113066f00084113153f6fef0113060f00801531153f078f107051f30607011513516fff0f1f135f31f5fffe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3625,3633),[31, 43, 87, 95, 99, 107, 108, 109, 143, 187, 199, 207, 243, 251, 252, 254, 283, 293, 294, 295, 300, 339, 347, 348, 350, 356, 360, 362, 364, 395, 437, 438, 439, 444, 451, 459, 460, 461, 500, 504, 505, 508]⟩,
  ⟨(3657,3667),[25, 30, 42, 81, 85, 97, 138, 141, 185, 194, 198, 242, 281, 338, 394, 449]⟩,
  ⟨(3689,3701),[17, 130]⟩,
  ⟨(3894,3902),[333, 334]⟩,
  ⟨(3926,3936),[115, 151, 157, 158, 165, 166, 171, 173, 174, 213, 214, 221, 222, 229, 230, 305, 306, 313, 314, 369, 370, 403, 409, 410, 465, 466, 473, 474]⟩,
  ⟨(3958,3970),[212, 216, 260, 408]⟩,
  ⟨(4163,4171),[303, 359, 367, 447, 503, 511]⟩,
  ⟨(4195,4205),[45, 101, 190, 246, 286, 298, 301, 342, 354, 358, 397, 441, 446, 453, 497, 501]⟩,
  ⟨(4227,4239),[37, 182, 278, 290, 389, 433]⟩,
  ⟨(4464,4474),[237, 238, 377, 378]⟩,
  ⟨(4496,4508),[159, 467]⟩,
  ⟨(4528,4542),[152, 164, 208, 304]⟩,
  ⟨(4560,4576),[144]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x41000000010115211500010817135f000000210113066f00084113153f6fef0113060f00801531153f078f107051f30607011513516fff0f1f135f31f5fffe = some 0x93f30000060f393ff3f700010f1f3f7f060695f5595f666f060ff5f75f7f6fff595f666f61f195f55f7f6ffff1f1f5f7060f393f93f36fff0f1f3f7ff3f7fffe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x93f30000060f393ff3f700010f1f3f7f060695f5595f666f060ff5f75f7f6fff595f666f61f195f55f7f6ffff1f1f5f7060f393f93f36fff0f1f3f7ff3f7fffe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2708
