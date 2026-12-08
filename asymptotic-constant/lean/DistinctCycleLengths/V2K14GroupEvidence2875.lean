module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis13

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2875
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(271, 272), (295, 296), (271, 272), (271, 272), (295, 296), (271, 272), (295, 296), (271, 272), (295, 296), (271, 272), (295, 296), (271, 272), (271, 272), (271, 272), (271, 272), (271, 272), (271, 272), (295, 296), (295, 296), (271, 272), (295, 296), (271, 272), (271, 272), (271, 272)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data52.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1132,1136),[1, 4, 24, 32, 64, 226]⟩,
  ⟨(1650,1656),[2, 392]⟩,
  ⟨(1674,1680),[5, 25, 162, 194]⟩,
  ⟨(1945,1952),[8, 16, 17, 21, 256, 260, 261, 285]⟩,
  ⟨(2192,2200),[6, 400]⟩,
  ⟨(2216,2224),[29, 130]⟩,
  ⟨(2240,2248),[34, 66, 128, 160, 192, 224, 266, 298, 330, 362, 424, 456]⟩,
  ⟨(2264,2272),[264]⟩,
  ⟨(2463,2472),[23, 55, 149, 213, 258, 322, 384, 416]⟩,
  ⟨(2487,2496),[40, 48, 49, 53, 320, 324, 325, 349]⟩,
  ⟨(2535,2544),[9, 12, 13, 20, 257, 280, 281, 284]⟩,
  ⟨(2734,2744),[7, 401]⟩,
  ⟨(2782,2792),[38, 70, 132, 164, 196, 228, 274, 306, 338, 370, 432, 464]⟩,
  ⟨(2806,2816),[268, 272, 296, 328]⟩,
  ⟨(2830,2840),[98, 488]⟩,
  ⟨(3029,3040),[202, 210, 211, 215, 418, 422, 423, 447]⟩,
  ⟨(3053,3064),[10, 14, 15, 18, 19, 22, 42, 46, 47, 50, 51, 54, 87, 119, 136, 140, 141, 144, 145, 148, 181, 200, 204, 205, 208, 209, 212, 245, 259, 262, 263, 282, 283, 287, 290, 323, 326, 327, 346, 347, 351, 354, 385, 388, 389, 408, 409, 413, 417, 420, 421, 440, 441, 445, 448, 480]⟩,
  ⟨(3077,3088),[41, 44, 45, 52, 321, 344, 345, 348]⟩,
  ⟨(3276,3288),[31, 405]⟩,
  ⟨(3300,3312),[277]⟩,
  ⟨(3324,3336),[39, 71, 133, 165, 197, 229, 275, 307, 339, 371, 433, 465]⟩,
  ⟨(3348,3360),[269, 273, 276, 300, 304, 332, 336, 360, 426, 458]⟩,
  ⟨(3372,3384),[102, 496]⟩,
  ⟨(3571,3584),[138, 146, 147, 151, 386, 390, 391, 415]⟩,
  ⟨(3619,3632),[203, 206, 207, 214, 419, 442, 443, 446]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1010100030501ef0305ffa32301f7000c0504bf0d15ff000d1504bf3f35ff0020003500fffd350020003500bf353500800044008000c500fff7c5a3fff7f6 := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3643,3656),[11, 43, 74, 78, 79, 82, 83, 86, 106, 110, 111, 114, 115, 118, 137, 168, 172, 173, 176, 177, 180, 201, 232, 236, 237, 240, 241, 244, 286, 291, 294, 295, 314, 315, 319, 350, 355, 358, 359, 378, 379, 383, 412, 444, 449, 452, 453, 472, 473, 477, 481, 484, 485, 504, 505, 509]⟩,
  ⟨(3842,3856),[309, 341]⟩,
  ⟨(3866,3880),[63, 95, 157, 189, 221, 253, 279, 311, 343, 375, 437, 469]⟩,
  ⟨(3890,3904),[301, 305, 308, 333, 337, 340, 364, 368, 430, 434, 462, 466]⟩,
  ⟨(3914,3928),[103, 497]⟩,
  ⟨(4161,4176),[139, 142, 143, 150, 387, 410, 411, 414]⟩,
  ⟨(4233,4248),[75, 107, 169, 233, 318, 382, 476, 508]⟩,
  ⟨(4336,4352),[407]⟩,
  ⟨(4384,4400),[373, 439, 471]⟩,
  ⟨(4432,4448),[365, 369, 372, 431, 435, 438, 463, 467, 470]⟩,
  ⟨(4456,4472),[127, 501]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x1010100030501ef0305ffa32301f7000c0504bf0d15ff000d1504bf3f35ff0020003500fffd350020003500bf353500800044008000c500fff7c5a3fff7f6 = some 0x3323013333efc533ffefc5ffffa301ffccbf35ccffbf35ffccbf35ccffbf35ff2033333520ffff352033333520ffff3580ccccc480ccccc580ffffc5a3fffff6 := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0x3323013333efc533ffefc5ffffa301ffccbf35ccffbf35ffccbf35ccffbf35ff2033333520ffff352033333520ffff3580ccccc480ccccc580ffffc5a3fffff6
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2875
