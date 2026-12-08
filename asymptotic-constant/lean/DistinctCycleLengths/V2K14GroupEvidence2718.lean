module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2718
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(277, 278), (277, 278), (277, 278), (271, 272), (287, 288), (265, 266), (277, 278), (265, 266), (271, 272), (277, 278), (265, 266), (294, 290), (277, 278), (255, 256), (289, 290), (289, 290), (299, 300), (289, 290)]
def word : Nat → Nat := fun i => (masks1_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1115),[93]⟩,
  ⟨(1118,1122),[5]⟩,
  ⟨(1120,1124),[9]⟩,
  ⟨(1124,1128),[1]⟩,
  ⟨(1130,1131),[53]⟩,
  ⟨(1130,1134),[0]⟩,
  ⟨(1628,1634),[10]⟩,
  ⟨(1636,1642),[26]⟩,
  ⟨(1644,1650),[3]⟩,
  ⟨(1657,1658),[92]⟩,
  ⟨(1658,1664),[49]⟩,
  ⟨(1660,1666),[8]⟩,
  ⟨(1683,1684),[52]⟩,
  ⟨(1700,1706),[2]⟩,
  ⟨(2176,2184),[18]⟩,
  ⟨(2186,2194),[6]⟩,
  ⟨(2188,2196),[14]⟩,
  ⟨(2192,2200),[27]⟩,
  ⟨(2194,2202),[22]⟩,
  ⟨(2197,2200),[65, 91]⟩,
  ⟨(2198,2206),[12, 19]⟩,
  ⟨(2200,2208),[46]⟩,
  ⟨(2203,2206),[57, 73]⟩,
  ⟨(2204,2212),[11, 20]⟩,
  ⟨(2205,2208),[58]⟩,
  ⟨(2208,2216),[30]⟩,
  ⟨(2209,2212),[61]⟩,
  ⟨(2210,2218),[15, 31, 48]⟩,
  ⟨(2216,2224),[16]⟩,
  ⟨(2218,2226),[28]⟩,
  ⟨(2219,2222),[59]⟩,
  ⟨(2220,2228),[4, 13, 29, 34]⟩,
  ⟨(2221,2224),[77]⟩,
  ⟨(2222,2230),[35]⟩,
  ⟨(2224,2232),[32]⟩,
  ⟨(2225,2228),[74]⟩,
  ⟨(2226,2234),[38]⟩,
  ⟨(2231,2234),[75]⟩,
  ⟨(2233,2236),[81]⟩,
  ⟨(2236,2244),[36]⟩,
  ⟨(2253,2256),[54]⟩,
  ⟨(2723,2728),[89]⟩,
  ⟨(2740,2750),[44]⟩,
  ⟨(2752,2762),[45]⟩,
  ⟨(2753,2758),[66]⟩,
  ⟨(2762,2772),[7]⟩,
  ⟨(2764,2774),[24]⟩,
  ⟨(2765,2770),[62]⟩,
  ⟨(2769,2774),[69]⟩,
  ⟨(2770,2780),[23]⟩,
  ⟨(2771,2776),[70]⟩,
  ⟨(2773,2778),[55]⟩,
  ⟨(2775,2780),[60]⟩,
  ⟨(2779,2784),[67]⟩,
  ⟨(2780,2790),[21, 33, 50]⟩,
  ⟨(2781,2786),[68]⟩,
  ⟨(2782,2792),[39]⟩,
  ⟨(2785,2790),[71]⟩,
  ⟨(2786,2796),[25]⟩,
  ⟨(2791,2796),[63, 79]⟩,
  ⟨(2792,2802),[17, 37]⟩,
  ⟨(2793,2798),[64, 85]⟩,
  ⟨(2797,2802),[78]⟩,
  ⟨(2803,2808),[83]⟩,
  ⟨(2807,2812),[76]⟩,
  ⟨(2808,2818),[40]⟩,
  ⟨(2809,2814),[82]⟩,
  ⟨(2810,2820),[41]⟩,
  ⟨(2813,2818),[80]⟩,
  ⟨(2815,2820),[86]⟩,
  ⟨(2821,2826),[87]⟩,
  ⟨(2825,2830),[84]⟩,
  ⟨(3266,3278),[42]⟩,
  ⟨(3292,3304),[43]⟩,
  ⟨(3299,3306),[90]⟩,
  ⟨(3300,3312),[51]⟩,
  ⟨(3315,3322),[56]⟩,
  ⟨(3322,3334),[47]⟩,
  ⟨(3341,3348),[72]⟩,
  ⟨(3397,3404),[88]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 94 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 94 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2718
