module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2142
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(298, 297), (298, 297), (306, 305), (298, 297), (298, 297), (306, 305), (298, 297), (298, 297), (308, 306), (298, 297), (298, 297), (298, 297), (295, 296), (298, 297), (298, 297), (277, 279), (298, 297), (298, 297)]
def word : Nat → Nat := fun i => (masks1_21[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1467,1469),[63]⟩,
  ⟨(1475,1476),[33]⟩,
  ⟨(1484,1487),[51]⟩,
  ⟨(1485,1490),[6]⟩,
  ⟨(1493,1498),[0, 14, 56]⟩,
  ⟨(1502,1508),[1]⟩,
  ⟨(1764,1767),[12]⟩,
  ⟨(1772,1775),[62]⟩,
  ⟨(1773,1777),[24]⟩,
  ⟨(1781,1785),[2, 96]⟩,
  ⟨(1789,1793),[50]⟩,
  ⟨(1790,1795),[85]⟩,
  ⟨(1790,1796),[20, 64]⟩,
  ⟨(1791,1798),[15]⟩,
  ⟨(1797,1801),[28]⟩,
  ⟨(1807,1814),[58]⟩,
  ⟨(2060,2062),[49]⟩,
  ⟨(2061,2065),[4]⟩,
  ⟨(2078,2083),[10]⟩,
  ⟨(2079,2086),[65]⟩,
  ⟨(2086,2091),[3, 29, 42, 83]⟩,
  ⟨(2357,2360),[107]⟩,
  ⟨(2365,2368),[35]⟩,
  ⟨(2366,2371),[5]⟩,
  ⟨(2374,2378),[32, 47]⟩,
  ⟨(2375,2381),[43, 61]⟩,
  ⟨(2376,2384),[57]⟩,
  ⟨(2383,2389),[37]⟩,
  ⟨(2384,2392),[7]⟩,
  ⟨(2392,2400),[71]⟩,
  ⟨(2393,2402),[8, 79]⟩,
  ⟨(2662,2666),[108]⟩,
  ⟨(2663,2669),[13, 26, 70]⟩,
  ⟨(2664,2671),[16, 76]⟩,
  ⟨(2670,2674),[89]⟩,
  ⟨(2671,2676),[53]⟩,
  ⟨(2672,2679),[25, 103]⟩,
  ⟨(2680,2687),[60, 97]⟩,
  ⟨(2681,2689),[39]⟩,
  ⟨(2682,2692),[22, 80]⟩,
  ⟨(2688,2695),[36]⟩,
  ⟨(2689,2697),[30, 86, 98]⟩,
  ⟨(2689,2698),[21, 77]⟩,
  ⟨(2690,2700),[59, 73]⟩,
  ⟨(2698,2708),[66]⟩,
  ⟨(2951,2956),[55]⟩,
  ⟨(2959,2964),[48, 88, 102]⟩,
  ⟨(2960,2966),[93]⟩,
  ⟨(2960,2967),[18]⟩,
  ⟨(2968,2975),[82]⟩,
  ⟨(2969,2977),[17, 75]⟩,
  ⟨(2976,2982),[52]⟩,
  ⟨(2977,2985),[11, 68, 90]⟩,
  ⟨(2978,2987),[31]⟩,
  ⟨(2978,2988),[78]⟩,
  ⟨(2985,2993),[84]⟩,
  ⟨(2986,2995),[38, 104]⟩,
  ⟨(2987,2998),[67]⟩,
  ⟨(2994,3003),[44]⟩,
  ⟨(3248,3254),[101]⟩,
  ⟨(3256,3262),[41, 54, 94]⟩,
  ⟨(3257,3264),[87]⟩,
  ⟨(3264,3270),[34]⟩,
  ⟨(3265,3272),[40, 105]⟩,
  ⟨(3265,3273),[19]⟩,
  ⟨(3266,3275),[69]⟩,
  ⟨(3273,3280),[46, 100]⟩,
  ⟨(3275,3286),[72]⟩,
  ⟨(3282,3291),[91]⟩,
  ⟨(3283,3293),[45]⟩,
  ⟨(3292,3304),[9]⟩,
  ⟨(3555,3565),[81]⟩,
  ⟨(3561,3568),[95]⟩,
  ⟨(3562,3571),[27]⟩,
  ⟨(3570,3578),[106]⟩,
  ⟨(3573,3586),[74]⟩,
  ⟨(3580,3591),[92]⟩,
  ⟨(3581,3594),[23]⟩,
  ⟨(3588,3599),[99]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffffffffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 109 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffffffffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 109 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2142
