module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14LargeBasis17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2855
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(284, 287), (270, 268), (284, 287), (270, 268), (284, 287), (284, 287), (284, 287), (270, 268), (284, 287), (284, 287), (270, 268), (284, 287), (270, 268), (284, 287), (284, 287), (270, 268), (270, 268), (284, 287), (284, 287), (270, 268), (284, 287), (284, 287), (284, 287), (284, 287)]
def word : Nat → Nat := RawBasis.wordAt V2K14Moving.LargeSpectra.data69.basis
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1110),[4, 24, 128, 304]⟩,
  ⟨(1406,1416),[2, 9, 32, 68]⟩,
  ⟨(1676,1684),[132, 296]⟩,
  ⟨(1946,1952),[1, 6, 17, 56, 64, 130, 134, 192, 195, 196, 256, 264, 272, 289, 313, 450]⟩,
  ⟨(2216,2220),[194, 257]⟩,
  ⟨(2244,2258),[8, 16, 65, 69, 193, 227, 251, 258, 262, 288, 390, 459]⟩,
  ⟨(2272,2296),[34, 77]⟩,
  ⟨(2514,2526),[5, 25, 48, 67, 219, 242, 260, 322]⟩,
  ⟨(2784,2794),[3, 7, 33, 49, 57, 66, 135, 197, 198, 202, 210, 265, 281, 312, 320, 324, 386, 448, 467, 482]⟩,
  ⟨(2812,2832),[12, 20, 38, 50, 54, 58, 73, 85, 89, 93, 99, 123, 162, 166, 182, 201, 205, 217, 266, 274, 292, 331, 357, 381]⟩,
  ⟨(3082,3100),[10, 14, 18, 22, 29, 35, 39, 40, 52, 59, 63, 71, 72, 76, 80, 84, 91, 97, 101, 114, 121, 125, 133, 142, 150, 167, 191, 200, 203, 208, 225, 226, 234, 249, 259, 267, 271, 290, 294, 297, 325, 326, 329, 333, 352, 356, 388, 399, 422, 457, 480, 491]⟩,
  ⟨(3324,3330),[131, 273, 452, 506]⟩,
  ⟨(3352,3368),[27, 31, 37, 61, 62, 74, 81, 82, 112, 116, 159, 178, 186, 190, 209, 213, 221, 240, 269, 270, 278, 316, 339, 353, 354, 377, 394, 398, 402, 406, 451, 481, 485, 505, 509]⟩,
  ⟨(3380,3406),[42, 46, 103, 127, 140, 148, 174, 335, 361, 365, 420, 489]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x26000a2700080a1d000000500044c454220022370008aa75130103570247ef5f0a05040e2a272f7fc44440c4805050fdaa1500aa2a3737bfef5745efab5757fe := by decide +kernel
theorem ends0 : part0.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def part1 : List BandGroup := [
  ⟨(3622,3636),[138, 146, 163, 187, 204, 211, 212, 229, 250, 253, 263, 275, 279, 314, 318, 321, 337, 341, 376, 380, 387, 391, 395, 407, 418, 446, 449, 453, 458, 461, 465, 466, 483, 484, 504, 507]⟩,
  ⟨(3650,3674),[44, 51, 75, 95, 98, 106, 117, 118, 157, 180, 207, 230, 283, 301, 349, 363]⟩,
  ⟨(3892,3904),[155, 244, 277, 378]⟩,
  ⟨(3920,3942),[78, 86, 104, 108, 165, 170, 189, 232, 243, 299, 303, 323, 343, 358, 397, 431, 444, 455, 475, 493]⟩,
  ⟨(3948,3980),[235, 327]⟩,
  ⟨(4162,4172),[403, 442, 469, 508]⟩,
  ⟨(4190,4210),[55, 83, 113, 122, 179, 183, 215, 241, 245, 254, 287, 330, 338, 345, 355, 379, 411, 415, 462, 470, 473, 477, 487, 511]⟩,
  ⟨(4218,4248),[110, 172, 367, 429]⟩,
  ⟨(4460,4478),[236, 382, 405, 427]⟩,
  ⟨(4488,4516),[115, 247, 347, 479]⟩,
  ⟨(4516,4554),[107, 119, 239, 351]⟩]
theorem mark1 : marks (part1.flatMap BandGroup.indices) 0x26000a2700080a1d000000500044c454220022370008aa75130103570247ef5f0a05040e2a272f7fc44440c4805050fdaa1500aa2a3737bfef5745efab5757fe = some 0xbf002abfaa6e6ebf5400a85488ececdc7f00aa7faaaeaeff5701ab578aefefdf6ebf9d6e2abfbf7fecdc54eca85454fdaeff5daeaa7f7fbfefdf55efab5757fe := by decide +kernel
theorem ends1 : part1.all (groupCheck 512 endpoints) := by decide +kernel
theorem strict1 : part1.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0 ++ part1
def tape : Nat := 0xbf002abfaa6e6ebf5400a85488ececdc7f00aa7faaaeaeff5701ab578aefefdf6ebf9d6e2abfbf7fecdc54eca85454fdaeff5daeaa7f7fbfefdf55efab5757fe
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  simp only [List.flatMap_append]
  apply marks_append _ _ _ _ _ ?_ mark1
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 512 endpoints) := by
  simp [groups,ends0,ends1]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0,strict1]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2855
