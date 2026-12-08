module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis12

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2623
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (279, 275), (274, 275), (274, 275), (274, 275), (269, 270), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 275), (274, 270), (274, 275), (274, 275)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data51.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1091,1095),[192]⟩,
  ⟨(1095,1096),[4]⟩,
  ⟨(1096,1100),[1, 2, 24, 112, 256]⟩,
  ⟨(1100,1101),[128]⟩,
  ⟨(1639,1645),[176]⟩,
  ⟨(1644,1645),[6, 28, 64]⟩,
  ⟨(1644,1650),[3, 104, 257]⟩,
  ⟨(1649,1650),[384]⟩,
  ⟨(2187,2195),[168]⟩,
  ⟨(2192,2195),[7, 30, 48, 108, 320]⟩,
  ⟨(2192,2200),[259]⟩,
  ⟨(2197,2200),[385]⟩,
  ⟨(2461,2470),[160]⟩,
  ⟨(2465,2466),[295, 319, 335]⟩,
  ⟨(2466,2470),[12, 14, 15, 32, 271, 288, 289, 291]⟩,
  ⟨(2466,2475),[8, 16, 96]⟩,
  ⟨(2470,2471),[399]⟩,
  ⟨(2735,2740),[172]⟩,
  ⟨(2740,2745),[31, 40, 110, 263, 304, 321]⟩,
  ⟨(2745,2750),[387]⟩,
  ⟨(3009,3015),[164, 166, 167, 188, 190, 191, 204, 206, 207, 423, 447, 463]⟩,
  ⟨(3009,3020),[161, 162, 163, 184, 200, 208, 416, 417, 419]⟩,
  ⟨(3014,3015),[36, 38, 39, 60, 62, 63, 76, 78, 79, 292, 293, 294, 316, 317, 318, 332, 333, 334, 343]⟩,
  ⟨(3014,3020),[13, 20, 22, 23, 33, 34, 35, 56, 72, 80, 100, 102, 103, 124, 126, 127, 268, 269, 270, 279, 290, 312, 313, 315, 328, 329, 331, 336, 337, 339, 359, 383]⟩,
  ⟨(3014,3025),[9, 10, 11, 17, 18, 19, 97, 98, 99, 120, 264, 265, 267, 272, 273, 275, 352, 353, 355]⟩,
  ⟨(3019,3020),[140, 142, 143, 396, 397, 398, 407, 487, 511]⟩,
  ⟨(3019,3025),[136, 144, 224, 392, 393, 395, 400, 401, 403, 480, 481, 483]⟩,
  ⟨(3283,3290),[174]⟩,
  ⟨(3288,3290),[44]⟩,
  ⟨(3288,3295),[111, 287, 296, 305, 323]⟩,
  ⟨(3293,3295),[391]⟩,
  ⟨(3557,3565),[165, 189, 205, 212, 214, 215, 420, 421, 422, 444, 445, 446, 460, 461, 462, 471]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x8000008b0080f000f00000fb008bfb8b8000008b008bfb0bfb0301ff808bfb8b0000000100d1f101f10151ff0001d101d101d1df0001d101d10111dfd1dfffde := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3557,3570),[185, 186, 187, 201, 202, 203, 209, 210, 211, 418, 440, 441, 443, 456, 457, 459, 464, 465, 467]⟩,
  ⟨(3562,3565),[37, 61, 77, 84, 86, 87, 340, 341, 342]⟩,
  ⟨(3562,3570),[21, 57, 58, 59, 73, 74, 75, 81, 82, 83, 101, 125, 276, 277, 278, 314, 330, 338, 356, 357, 358, 380, 381, 382]⟩,
  ⟨(3562,3575),[121, 122, 123, 266, 274, 354, 376, 377, 379]⟩,
  ⟨(3567,3570),[141, 148, 150, 151, 228, 230, 231, 252, 254, 255, 404, 405, 406, 484, 485, 486, 508, 509, 510]⟩,
  ⟨(3567,3575),[137, 138, 139, 145, 146, 147, 225, 226, 227, 248, 394, 402, 482, 504, 505, 507]⟩,
  ⟨(3831,3840),[175]⟩,
  ⟨(3836,3840),[46, 300, 327]⟩,
  ⟨(3836,3845),[297, 307, 367]⟩,
  ⟨(3841,3845),[415]⟩,
  ⟨(4105,4115),[213, 468, 469, 470]⟩,
  ⟨(4105,4120),[442, 458, 466]⟩,
  ⟨(4110,4115),[85]⟩,
  ⟨(4110,4125),[378]⟩,
  ⟨(4115,4120),[149, 229, 253]⟩,
  ⟨(4115,4125),[249, 250, 251, 506]⟩,
  ⟨(4379,4390),[431]⟩,
  ⟨(4384,4390),[47, 301, 302, 303, 311, 351]⟩,
  ⟨(4384,4395),[299]⟩,
  ⟨(4389,4395),[495]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x8000008b0080f000f00000fb008bfb8b8000008b008bfb0bfb0301ff808bfb8b0000000100d1f101f10151ff0001d101d101d1df0001d101d10111dfd1dfffde = some 0xff0080ff00ffff00ff0080ff80ffff8bff0080ff80ffff8bff8bfbff80ffff8bff0000ff00ffff01ff01d1ff00ffff01ff01d1ff00ffff01ff01d1ffd1ffffde := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xff0080ff00ffff00ff0080ff80ffff8bff0080ff80ffff8bff8bfbff80ffff8bff0000ff00ffff01ff01d1ff00ffff01ff01d1ff00ffff01ff01d1ffd1ffffde
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2623
