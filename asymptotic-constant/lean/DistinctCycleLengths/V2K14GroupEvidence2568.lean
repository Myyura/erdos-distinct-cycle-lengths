module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2568
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 302), (272, 273), (270, 285), (268, 273), (272, 287), (272, 273), (272, 249), (272, 273), (272, 249), (272, 273), (272, 273), (272, 273), (272, 275), (302, 302), (302, 302), (302, 302), (272, 273), (272, 273), (302, 302), (302, 302), (302, 302)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1102,1148),[2]⟩,
  ⟨(1148,1150),[51, 76, 136]⟩,
  ⟨(1148,1152),[5]⟩,
  ⟨(1149,1150),[94]⟩,
  ⟨(1151,1176),[0]⟩,
  ⟨(1650,1692),[4]⟩,
  ⟨(1674,1695),[1]⟩,
  ⟨(1686,1722),[95]⟩,
  ⟨(1692,1696),[75, 118]⟩,
  ⟨(1692,1698),[50]⟩,
  ⟨(1693,1696),[52]⟩,
  ⟨(1899,1902),[6]⟩,
  ⟨(1900,1903),[14]⟩,
  ⟨(2196,2236),[49]⟩,
  ⟨(2220,2230),[96]⟩,
  ⟨(2222,2239),[3]⟩,
  ⟨(2230,2268),[53]⟩,
  ⟨(2236,2242),[117]⟩,
  ⟨(2236,2244),[74]⟩,
  ⟨(2237,2242),[28]⟩,
  ⟨(2503,2506),[9, 44, 68, 77, 110, 119, 137]⟩,
  ⟨(2503,2507),[18, 32, 56, 98]⟩,
  ⟨(2504,2505),[19, 20, 33, 34, 57, 58, 99, 100]⟩,
  ⟨(2504,2507),[17, 36, 60, 85, 102, 127, 145]⟩,
  ⟨(2505,2506),[11, 12, 41, 42, 65, 66, 107, 108]⟩,
  ⟨(2505,2507),[15, 16]⟩,
  ⟨(2505,2513),[7, 8]⟩,
  ⟨(2507,2513),[10, 40, 64, 106]⟩,
  ⟨(2742,2780),[73]⟩,
  ⟨(2766,2774),[54]⟩,
  ⟨(2768,2774),[97]⟩,
  ⟨(2768,2783),[48]⟩,
  ⟨(2774,2814),[29]⟩,
  ⟨(2780,2790),[116]⟩,
  ⟨(2781,2788),[25]⟩,
  ⟨(3107,3110),[47, 71, 80, 113, 122, 140, 166]⟩,
  ⟨(3107,3111),[21, 35, 59, 89, 101, 131, 149, 154]⟩,
  ⟨(3108,3109),[90, 91, 132, 133, 150, 151, 155, 156]⟩,
  ⟨(3108,3111),[39, 63, 88, 105, 130, 148, 158]⟩,
  ⟨(3109,3110),[82, 83, 124, 125, 142, 143, 163, 164]⟩,
  ⟨(3109,3111),[37, 38, 61, 62, 86, 87, 103, 104, 128, 129, 146, 147]⟩,
  ⟨(3109,3117),[45, 46, 69, 70, 78, 79, 111, 112, 120, 121, 138, 139]⟩,
  ⟨(3111,3117),[13, 43, 67, 81, 109, 123, 141, 162]⟩,
  ⟨(3288,3324),[115]⟩,
  ⟨(3312,3318),[30]⟩,
  ⟨(3314,3318),[55, 135]⟩,
  ⟨(3314,3327),[72]⟩,
  ⟨(3318,3360),[26]⟩,
  ⟨(3325,3336),[23]⟩,
  ⟨(3711,3714),[169]⟩,
  ⟨(3711,3715),[92, 134, 152, 157]⟩,
  ⟨(3712,3715),[161]⟩,
  ⟨(3713,3715),[159, 160]⟩,
  ⟨(3713,3721),[167, 168]⟩,
  ⟨(3715,3721),[84, 126, 144, 165]⟩,
  ⟨(3834,3869),[22]⟩,
  ⟨(3858,3862),[27]⟩,
  ⟨(3860,3862),[31, 93, 153]⟩,
  ⟨(3860,3871),[114]⟩,
  ⟨(3862,3908),[24]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2568
