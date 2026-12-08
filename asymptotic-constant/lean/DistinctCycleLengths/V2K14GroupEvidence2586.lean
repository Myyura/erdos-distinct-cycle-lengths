module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2586
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 291), (268, 270), (244, 294), (268, 270), (268, 270), (268, 270), (304, 258), (268, 270), (280, 282), (280, 282), (268, 270), (268, 270), (268, 270), (294, 291), (294, 291), (306, 303), (292, 270), (268, 270), (294, 291), (294, 291), (318, 279)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1196),[2]⟩,
  ⟨(1122,1124),[5, 94, 136]⟩,
  ⟨(1124,1134),[0]⟩,
  ⟨(1134,1160),[51]⟩,
  ⟨(1146,1148),[76]⟩,
  ⟨(1650,1732),[4]⟩,
  ⟨(1660,1662),[52]⟩,
  ⟨(1660,1674),[95]⟩,
  ⟨(1674,1696),[50, 75]⟩,
  ⟨(1684,1686),[1, 118]⟩,
  ⟨(1900,1914),[6]⟩,
  ⟨(1902,1912),[14]⟩,
  ⟨(2196,2214),[53]⟩,
  ⟨(2202,2304),[49]⟩,
  ⟨(2214,2232),[74, 117]⟩,
  ⟨(2220,2226),[3, 28, 96]⟩,
  ⟨(2448,2548),[17, 19]⟩,
  ⟨(2460,2536),[7, 33, 57, 99]⟩,
  ⟨(2484,2500),[16, 18, 20, 64, 66, 68, 106, 108, 110, 145]⟩,
  ⟨(2488,2496),[8, 10, 12, 32, 34, 36, 56, 58, 60, 77, 98, 100, 102, 119, 137]⟩,
  ⟨(2488,2508),[9, 11]⟩,
  ⟨(2496,2500),[15, 65, 107]⟩,
  ⟨(2508,2524),[40, 42, 44, 85, 127]⟩,
  ⟨(2520,2524),[41]⟩,
  ⟨(2742,2840),[73]⟩,
  ⟨(2754,2768),[25, 116]⟩,
  ⟨(2756,2766),[54, 97]⟩,
  ⟨(2756,2778),[29]⟩,
  ⟨(2778,2792),[48]⟩,
  ⟨(3030,3136),[67, 69, 109, 111, 148, 150]⟩,
  ⟨(3042,3124),[13, 39, 63, 78, 105, 120, 138, 155]⟩,
  ⟨(3054,3160),[43, 45, 88, 90, 130, 132]⟩,
  ⟨(3066,3088),[70, 112, 147, 149, 151]⟩,
  ⟨(3076,3078),[38, 62, 79, 81, 83, 104, 121, 123, 125, 139, 141, 143, 154, 156, 158]⟩,
  ⟨(3076,3090),[35, 37, 59, 61, 80, 82, 101, 103, 122, 124, 140, 142]⟩,
  ⟨(3078,3088),[21, 71, 113, 146]⟩,
  ⟨(3090,3112),[46, 87, 89, 91, 129, 131, 133, 162, 164, 166]⟩,
  ⟨(3102,3112),[47, 86, 128, 163]⟩,
  ⟨(3282,3376),[115]⟩,
  ⟨(3292,3306),[55]⟩,
  ⟨(3294,3304),[23]⟩,
  ⟨(3304,3306),[26]⟩,
  ⟨(3316,3330),[30]⟩,
  ⟨(3318,3328),[72, 135]⟩,
  ⟨(3624,3712),[84, 126, 144, 161]⟩,
  ⟨(3636,3748),[165, 167]⟩,
  ⟨(3660,3664),[160]⟩,
  ⟨(3660,3676),[152]⟩,
  ⟨(3664,3672),[157, 159]⟩,
  ⟨(3672,3700),[168]⟩,
  ⟨(3684,3700),[92, 134, 169]⟩,
  ⟨(3822,3912),[22]⟩,
  ⟨(3840,3846),[24]⟩,
  ⟨(3852,3870),[31]⟩,
  ⟨(3858,3864),[27, 93, 114, 153]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 170 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 170 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2586
