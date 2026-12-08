module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2810
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(296, 292), (271, 274), (271, 274), (271, 274), (271, 274), (247, 226), (271, 274), (283, 286), (271, 274), (259, 274), (271, 274), (259, 274), (271, 274), (296, 292), (320, 292), (296, 268), (271, 298), (271, 274), (296, 292), (296, 292), (296, 292)]
def word : Nat → Nat := fun i => (masks1_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1096,1146),[136]⟩,
  ⟨(1108,1134),[76]⟩,
  ⟨(1132,1134),[0, 2, 5, 51, 94]⟩,
  ⟨(1620,1640),[118]⟩,
  ⟨(1644,1688),[52]⟩,
  ⟨(1676,1680),[1, 4, 50, 95]⟩,
  ⟨(1676,1704),[75]⟩,
  ⟨(1861,1870),[6]⟩,
  ⟨(1897,1954),[14]⟩,
  ⟨(2168,2182),[28]⟩,
  ⟨(2182,2216),[117]⟩,
  ⟨(2192,2230),[53]⟩,
  ⟨(2218,2228),[3, 49, 96]⟩,
  ⟨(2218,2252),[74]⟩,
  ⟨(2430,2477),[77]⟩,
  ⟨(2453,2454),[7, 8, 9, 10, 11, 12, 40, 41, 42, 44, 98, 99, 100, 102, 127]⟩,
  ⟨(2477,2478),[64, 65, 66, 68, 145]⟩,
  ⟨(2489,2490),[32, 33, 34, 36, 119]⟩,
  ⟨(2489,2538),[15, 16, 17, 18, 19, 20, 106, 107, 108, 110]⟩,
  ⟨(2513,2514),[56, 57, 58, 60, 85, 137]⟩,
  ⟨(2716,2724),[29]⟩,
  ⟨(2724,2764),[25, 116]⟩,
  ⟨(2740,2772),[54]⟩,
  ⟨(2760,2776),[48, 97]⟩,
  ⟨(2760,2800),[73]⟩,
  ⟨(3014,3069),[78, 79, 80, 81, 82, 83, 154, 155, 156, 158]⟩,
  ⟨(3038,3045),[13, 43, 45, 46, 47, 101, 103, 104, 105, 128, 129, 130, 131, 132, 133]⟩,
  ⟨(3062,3069),[67, 69, 70, 71, 146, 147, 148, 149, 150, 151]⟩,
  ⟨(3074,3081),[35, 37, 38, 39, 120, 121, 122, 123, 124, 125]⟩,
  ⟨(3081,3122),[21, 109, 111, 112, 113]⟩,
  ⟨(3098,3105),[59, 61, 62, 63, 86, 87, 88, 89, 90, 91, 138, 139, 140, 141, 142, 143, 162, 163, 164, 166]⟩,
  ⟨(3264,3266),[30]⟩,
  ⟨(3266,3312),[23, 26, 115]⟩,
  ⟨(3288,3314),[55]⟩,
  ⟨(3302,3324),[135]⟩,
  ⟨(3302,3348),[72]⟩,
  ⟨(3598,3661),[84, 157, 159, 160, 161]⟩,
  ⟨(3622,3637),[134]⟩,
  ⟨(3646,3661),[152]⟩,
  ⟨(3658,3673),[126]⟩,
  ⟨(3682,3697),[92, 144, 165, 167, 168, 169]⟩,
  ⟨(3808,3812),[31]⟩,
  ⟨(3808,3860),[22, 24, 27, 114]⟩,
  ⟨(3836,3856),[93]⟩,
  ⟨(3844,3896),[153]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2810
