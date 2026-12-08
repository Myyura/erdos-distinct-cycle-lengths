module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2558
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 289), (272, 275), (272, 275), (272, 275), (272, 275), (272, 251), (272, 275), (272, 275), (272, 275), (272, 275), (272, 275), (272, 275), (272, 275), (269, 289), (293, 289), (293, 289), (272, 275), (272, 275), (293, 289), (293, 289), (269, 265)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1106),[0, 2, 136]⟩,
  ⟨(1106,1128),[94]⟩,
  ⟨(1128,1130),[5, 51, 76]⟩,
  ⟨(1626,1654),[95]⟩,
  ⟨(1650,1654),[4, 118]⟩,
  ⟨(1654,1674),[52]⟩,
  ⟨(1674,1678),[1, 50, 75]⟩,
  ⟨(1901,1904),[6]⟩,
  ⟨(1904,1925),[14]⟩,
  ⟨(2180,2194),[53]⟩,
  ⟨(2194,2204),[49, 117]⟩,
  ⟨(2194,2228),[96]⟩,
  ⟨(2204,2218),[28]⟩,
  ⟨(2218,2228),[3, 74]⟩,
  ⟨(2442,2455),[99]⟩,
  ⟨(2442,2479),[107]⟩,
  ⟨(2455,2466),[7, 9, 11, 41, 65]⟩,
  ⟨(2466,2479),[15, 17, 19, 33, 57, 98, 100, 102, 127, 145]⟩,
  ⟨(2466,2503),[106, 108, 110, 119, 137]⟩,
  ⟨(2479,2490),[8, 10, 12, 40, 42, 44, 64, 66, 68, 77]⟩,
  ⟨(2490,2503),[16, 18, 20, 32, 34, 36, 56, 58, 60, 85]⟩,
  ⟨(2730,2738),[29]⟩,
  ⟨(2738,2754),[73, 116]⟩,
  ⟨(2738,2778),[97]⟩,
  ⟨(2754,2762),[25, 54]⟩,
  ⟨(2762,2778),[48]⟩,
  ⟨(3028,3033),[101, 103, 105, 128, 130, 132, 146, 148, 150, 155]⟩,
  ⟨(3028,3057),[109, 111, 113, 120, 122, 124, 138, 140, 142, 163]⟩,
  ⟨(3033,3052),[13, 43, 45, 47, 67, 69, 71, 78, 80, 82]⟩,
  ⟨(3052,3057),[21, 35, 37, 39, 59, 61, 63, 86, 88, 90, 104, 129, 131, 133, 147, 149, 151, 154, 156, 158]⟩,
  ⟨(3052,3081),[112, 121, 123, 125, 139, 141, 143, 162, 164, 166]⟩,
  ⟨(3057,3076),[46, 70, 79, 81, 83]⟩,
  ⟨(3076,3081),[38, 62, 87, 89, 91]⟩,
  ⟨(3258,3280),[115]⟩,
  ⟨(3280,3282),[26]⟩,
  ⟨(3282,3328),[135]⟩,
  ⟨(3304,3306),[23, 30, 55]⟩,
  ⟨(3306,3328),[72]⟩,
  ⟨(3611,3614),[134, 152, 157, 159, 161]⟩,
  ⟨(3611,3638),[84]⟩,
  ⟨(3614,3635),[126, 144, 165, 167, 169]⟩,
  ⟨(3635,3638),[92, 160]⟩,
  ⟨(3638,3659),[168]⟩,
  ⟨(3826,3830),[22, 24]⟩,
  ⟨(3826,3854),[114]⟩,
  ⟨(3826,3878),[153]⟩,
  ⟨(3850,3854),[27, 31, 93]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2558
