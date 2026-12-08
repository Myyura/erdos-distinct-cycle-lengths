module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2435
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 298), (354, 351), (300, 298), (300, 298), (216, 214), (162, 161), (216, 214), (300, 301), (300, 301), (300, 301), (300, 301), (292, 293), (292, 293), (354, 351), (300, 298), (288, 289), (288, 289), (312, 313), (288, 289), (288, 289), (288, 289)]
def word : Nat → Nat := fun i => (masks1_136[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1192,1200),[57]⟩,
  ⟨(1298,1308),[100, 143]⟩,
  ⟨(1448,1453),[18]⟩,
  ⟨(1464,1469),[6, 44]⟩,
  ⟨(1472,1477),[40]⟩,
  ⟨(1488,1493),[13, 50]⟩,
  ⟨(1752,1758),[56]⟩,
  ⟨(1760,1766),[19, 31]⟩,
  ⟨(1800,1806),[8]⟩,
  ⟨(1907,1912),[1, 3, 15, 29, 61, 70, 145, 166]⟩,
  ⟨(1915,1920),[0, 101]⟩,
  ⟨(1939,1944),[7, 107]⟩,
  ⟨(2196,2200),[2, 16, 60, 157]⟩,
  ⟨(2204,2208),[5, 43, 106, 133]⟩,
  ⟨(2220,2224),[11, 36, 85, 153]⟩,
  ⟨(2352,2360),[48]⟩,
  ⟨(2360,2368),[27, 39]⟩,
  ⟨(2503,2512),[59, 80, 102, 123]⟩,
  ⟨(2511,2520),[58, 144]⟩,
  ⟨(2535,2544),[64, 150]⟩,
  ⟨(2609,2620),[104, 113, 147, 156]⟩,
  ⟨(2648,2657),[34]⟩,
  ⟨(2672,2681),[25]⟩,
  ⟨(2774,2776),[22, 46, 75, 178]⟩,
  ⟨(2790,2792),[17, 33, 115, 126]⟩,
  ⟨(2792,2800),[71, 114]⟩,
  ⟨(2798,2800),[4, 30, 41, 53, 81, 97, 148, 174]⟩,
  ⟨(2800,2808),[63, 90, 149, 176]⟩,
  ⟨(2806,2808),[14, 51, 112, 138]⟩,
  ⟨(2816,2824),[67, 110]⟩,
  ⟨(2822,2824),[9, 23, 65, 162]⟩,
  ⟨(2898,2908),[103, 146]⟩,
  ⟨(2922,2932),[128, 171]⟩,
  ⟨(3071,3072),[49, 137]⟩,
  ⟨(3079,3080),[20, 32, 116, 125]⟩,
  ⟨(3087,3088),[21, 28, 35, 42, 45, 47, 52, 54, 84, 89, 91, 96, 160, 165, 179, 184]⟩,
  ⟨(3095,3096),[55, 142]⟩,
  ⟨(3103,3104),[26, 38, 121, 130]⟩,
  ⟨(3111,3112),[10, 12, 24, 37, 68, 77, 152, 172]⟩,
  ⟨(3370,3376),[92, 135]⟩,
  ⟨(3386,3392),[72, 83, 158, 169]⟩,
  ⟨(3394,3400),[62, 88, 105, 131]⟩,
  ⟨(3402,3408),[69, 95, 155, 181]⟩,
  ⟨(3418,3424),[76, 119]⟩,
  ⟨(3476,3484),[118, 161]⟩,
  ⟨(3500,3508),[124, 140, 167, 183]⟩,
  ⟨(3524,3532),[108, 151]⟩,
  ⟨(3667,3672),[94, 180]⟩,
  ⟨(3675,3680),[73, 82, 159, 168]⟩,
  ⟨(3683,3688),[74, 79, 93, 98, 117, 122, 136, 141]⟩,
  ⟨(3691,3696),[99, 185]⟩,
  ⟨(3699,3704),[78, 87, 164, 173]⟩,
  ⟨(3707,3712),[66, 86, 109, 129]⟩,
  ⟨(3789,3796),[127, 132, 134, 139, 170, 175, 177, 182]⟩,
  ⟨(3813,3820),[111, 120, 154, 163]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3ffffffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 186 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3ffffffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 186 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2435
