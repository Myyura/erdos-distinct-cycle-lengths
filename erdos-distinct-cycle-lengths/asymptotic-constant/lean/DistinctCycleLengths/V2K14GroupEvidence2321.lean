module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2321
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(288, 288), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (288, 288), (275, 276), (288, 288), (275, 276), (288, 288), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (275, 276), (288, 288), (275, 276), (275, 276), (288, 288), (288, 288), (288, 288)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data49.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1126,1128),[1, 3, 6, 60, 64, 384]⟩,
  ⟨(1388,1392),[128, 352]⟩,
  ⟨(1676,1680),[2, 5, 58, 448]⟩,
  ⟨(1938,1944),[129, 348]⟩,
  ⟨(1964,1968),[160, 192, 224, 256, 288, 320]⟩,
  ⟨(2226,2232),[4, 8, 9, 10, 12, 16, 17, 18, 20, 40, 48, 57]⟩,
  ⟨(2252,2256),[32]⟩,
  ⟨(2488,2496),[130, 136, 144, 208, 264, 328, 336, 346]⟩,
  ⟨(2514,2520),[156, 193, 220, 257, 284, 321]⟩,
  ⟨(2776,2784),[56, 80, 81, 82, 84, 104, 392, 393, 394, 396, 432]⟩,
  ⟨(2802,2808),[11, 13, 14, 15, 19, 21, 22, 23, 28, 33, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 96, 416]⟩,
  ⟨(3038,3048),[132, 345]⟩,
  ⟨(3064,3072),[137, 138, 139, 140, 141, 142, 145, 146, 147, 148, 149, 150, 154, 168, 169, 170, 172, 176, 177, 178, 180, 194, 200, 209, 210, 211, 212, 213, 214, 218, 232, 233, 234, 236, 258, 265, 266, 267, 268, 269, 270, 272, 282, 304, 305, 306, 308, 322, 329, 330, 331, 332, 333, 334, 337, 338, 339, 340, 341, 342, 360, 361, 362, 364, 368, 369, 370, 372]⟩,
  ⟨(3326,3336),[456, 457, 458, 460, 464, 465, 466, 468, 488, 496]⟩,
  ⟨(3352,3360),[26, 29, 34, 83, 85, 86, 87, 92, 97, 105, 106, 107, 108, 109, 110, 395, 397, 398, 399, 412, 417, 433, 434, 435, 436, 437, 438]⟩,
  ⟨(3378,3384),[47, 55]⟩,
  ⟨(3588,3600),[184, 344]⟩,
  ⟨(3614,3624),[153, 196, 217, 260, 281, 324]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1010000171701007f00031000ff0100171701177f7f170017000116017f1700001701167f011701171701167f7f1700007f0310ff000117ffff0734ffff7e := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3640,3648),[143, 151, 171, 173, 174, 175, 179, 181, 182, 183, 201, 202, 203, 204, 205, 206, 215, 235, 237, 238, 239, 240, 241, 242, 244, 271, 273, 274, 275, 276, 277, 278, 296, 297, 298, 300, 307, 309, 310, 311, 335, 343, 363, 365, 366, 367, 371, 373, 374, 375]⟩,
  ⟨(3876,3888),[24]⟩,
  ⟨(3902,3912),[25, 27, 30, 36, 90, 93, 98, 410, 413, 418, 459, 461, 462, 463, 467, 469, 470, 471, 489, 490, 491, 492, 493, 494, 497, 498, 499, 500, 501, 502]⟩,
  ⟨(3928,3936),[111, 439]⟩,
  ⟨(4164,4176),[152, 216, 248, 280, 312, 376]⟩,
  ⟨(4216,4224),[207, 243, 245, 246, 247, 279, 299, 301, 302, 303]⟩,
  ⟨(4400,4416),[472]⟩,
  ⟨(4426,4440),[88, 408]⟩,
  ⟨(4452,4464),[89, 91, 94, 100, 409, 411, 414, 420]⟩,
  ⟨(4478,4488),[495, 503]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1010000171701007f00031000ff0100171701177f7f170017000116017f1700001701167f011701171701167f7f1700007f0310ff000117ffff0734ffff7e = some 0xffff0001ffff0100ff00177f00ff0101ffff0117ffff1701ffff0117ffff1701ffff0117ffff1701ffff0117ffff170000ff177fff000117ffff177fffff7e := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xffff0001ffff0100ff00177f00ff0101ffff0117ffff1701ffff0117ffff1701ffff0117ffff1701ffff0117ffff170000ff177fff000117ffff177fffff7e
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2321
