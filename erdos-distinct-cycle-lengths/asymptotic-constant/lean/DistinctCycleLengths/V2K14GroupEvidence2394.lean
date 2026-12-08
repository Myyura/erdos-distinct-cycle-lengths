module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2394
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(299, 296), (299, 296), (240, 243), (288, 288), (306, 304), (288, 288), (285, 287), (285, 287), (306, 304), (225, 224), (285, 287), (272, 272), (285, 287), (288, 288), (306, 304), (225, 224), (306, 304), (285, 287), (285, 287), (272, 272), (272, 272)]
def word : Nat → Nat := fun i => (masks1_123[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1118),[1, 6, 8]⟩,
  ⟨(1168,1174),[94]⟩,
  ⟨(1184,1188),[138]⟩,
  ⟨(1472,1476),[102]⟩,
  ⟨(1488,1498),[14]⟩,
  ⟨(1504,1512),[58]⟩,
  ⟨(1630,1632),[87]⟩,
  ⟨(1640,1641),[3]⟩,
  ⟨(1684,1692),[4, 10, 12]⟩,
  ⟨(1710,1722),[11]⟩,
  ⟨(1776,1786),[50]⟩,
  ⟨(1918,1920),[29]⟩,
  ⟨(1928,1929),[17, 22, 66, 110]⟩,
  ⟨(2096,2110),[139]⟩,
  ⟨(2174,2176),[81, 86, 93]⟩,
  ⟨(2184,2185),[0, 2, 5]⟩,
  ⟨(2202,2204),[84]⟩,
  ⟨(2206,2208),[131]⟩,
  ⟨(2210,2215),[7]⟩,
  ⟨(2216,2217),[97]⟩,
  ⟨(2249,2252),[80]⟩,
  ⟨(2462,2464),[23, 28, 35]⟩,
  ⟨(2472,2473),[15, 16, 18, 24, 30, 31, 68, 74, 75, 112, 118, 119]⟩,
  ⟨(2490,2492),[26]⟩,
  ⟨(2494,2496),[154]⟩,
  ⟨(2498,2503),[19, 32, 76, 120]⟩,
  ⟨(2504,2505),[105, 147]⟩,
  ⟨(2510,2518),[73, 117]⟩,
  ⟨(2537,2540),[61, 142]⟩,
  ⟨(2746,2748),[83, 91]⟩,
  ⟨(2750,2752),[125, 130, 137]⟩,
  ⟨(2754,2759),[9, 13]⟩,
  ⟨(2760,2761),[95, 96, 98]⟩,
  ⟨(2778,2780),[128]⟩,
  ⟨(2786,2791),[99]⟩,
  ⟨(2793,2796),[82, 88, 89]⟩,
  ⟨(2798,2806),[43]⟩,
  ⟨(2822,2823),[90]⟩,
  ⟨(2825,2828),[36, 53, 124, 161]⟩,
  ⟨(3034,3036),[25, 33]⟩,
  ⟨(3038,3040),[148, 153, 160]⟩,
  ⟨(3042,3047),[20, 21, 27, 34, 71, 78, 115, 122]⟩,
  ⟨(3048,3049),[103, 104, 106, 149, 155, 156]⟩,
  ⟨(3054,3062),[67, 72, 79, 111, 116, 123]⟩,
  ⟨(3066,3068),[151]⟩,
  ⟨(3074,3079),[107, 157]⟩,
  ⟨(3081,3084),[59, 60, 62, 140, 141, 143]⟩,
  ⟨(3084,3088),[70, 114]⟩,
  ⟨(3110,3111),[63, 144]⟩,
  ⟨(3322,3324),[127, 135]⟩,
  ⟨(3330,3335),[100, 101]⟩,
  ⟨(3342,3350),[37, 42, 49]⟩,
  ⟨(3366,3367),[85, 92]⟩,
  ⟨(3369,3372),[38, 44, 45, 51, 52, 54, 126, 132, 133, 162, 164, 165]⟩,
  ⟨(3372,3376),[40]⟩,
  ⟨(3398,3399),[46, 55, 134, 166]⟩,
  ⟨(3610,3612),[150, 158]⟩,
  ⟨(3618,3623),[108, 109, 152, 159]⟩,
  ⟨(3628,3632),[69, 77, 113, 121]⟩,
  ⟨(3654,3655),[64, 65, 145, 146]⟩,
  ⟨(3916,3920),[39, 47]⟩,
  ⟨(3942,3943),[41, 48, 56, 57, 129, 136, 163, 167]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xffffffffffffffffffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 168 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xffffffffffffffffffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 168 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2394
