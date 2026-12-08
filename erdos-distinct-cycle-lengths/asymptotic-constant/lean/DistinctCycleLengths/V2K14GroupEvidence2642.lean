module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2642
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(301, 302), (301, 302), (301, 302), (301, 302), (301, 302), (277, 278), (277, 278), (301, 302), (301, 302), (301, 302), (301, 302), (335, 316), (301, 302), (301, 302), (301, 302), (277, 278), (311, 292), (301, 307)]
def word : Nat → Nat := fun i => (masks1_23[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1433,1438),[3]⟩,
  ⟨(1476,1491),[28]⟩,
  ⟨(1481,1486),[14]⟩,
  ⟨(1481,1491),[0]⟩,
  ⟨(1490,1525),[61]⟩,
  ⟨(1505,1510),[7, 29]⟩,
  ⟨(1505,1515),[87]⟩,
  ⟨(1754,1768),[24]⟩,
  ⟨(1758,1769),[15]⟩,
  ⟨(1778,1792),[1]⟩,
  ⟨(1782,1788),[22]⟩,
  ⟨(1782,1793),[30]⟩,
  ⟨(1783,1792),[83]⟩,
  ⟨(1802,1816),[55]⟩,
  ⟨(1806,1812),[36]⟩,
  ⟨(1807,1816),[10, 32]⟩,
  ⟨(1826,1840),[75, 96]⟩,
  ⟨(2056,2069),[5]⟩,
  ⟨(2080,2093),[9, 59]⟩,
  ⟨(2083,2095),[19]⟩,
  ⟨(2094,2127),[94]⟩,
  ⟨(2104,2117),[82]⟩,
  ⟨(2109,2117),[2]⟩,
  ⟨(2128,2141),[69]⟩,
  ⟨(2358,2370),[12]⟩,
  ⟨(2360,2368),[18]⟩,
  ⟨(2360,2373),[4, 51]⟩,
  ⟨(2372,2404),[57]⟩,
  ⟨(2382,2394),[20, 86]⟩,
  ⟨(2384,2392),[43]⟩,
  ⟨(2384,2397),[8]⟩,
  ⟨(2396,2428),[67, 88]⟩,
  ⟨(2411,2418),[60]⟩,
  ⟨(2425,2452),[105]⟩,
  ⟨(2641,2647),[13, 35]⟩,
  ⟨(2655,2681),[108]⟩,
  ⟨(2660,2671),[16, 78, 99]⟩,
  ⟨(2661,2670),[26]⟩,
  ⟨(2661,2675),[23, 33, 44]⟩,
  ⟨(2674,2705),[80]⟩,
  ⟨(2679,2705),[89]⟩,
  ⟨(2684,2695),[31, 48]⟩,
  ⟨(2685,2694),[50]⟩,
  ⟨(2685,2699),[37, 54]⟩,
  ⟨(2689,2695),[25, 56]⟩,
  ⟨(2708,2719),[62]⟩,
  ⟨(2713,2719),[39, 66, 97]⟩,
  ⟨(2732,2743),[102]⟩,
  ⟨(2943,2948),[6]⟩,
  ⟨(2962,2972),[34, 45, 73]⟩,
  ⟨(2976,3006),[91, 107]⟩,
  ⟨(2981,3006),[95]⟩,
  ⟨(2986,2996),[38, 65]⟩,
  ⟨(2986,3001),[27, 47]⟩,
  ⟨(2991,2996),[17, 52, 63]⟩,
  ⟨(3000,3030),[76]⟩,
  ⟨(3005,3030),[85]⟩,
  ⟨(3010,3020),[90]⟩,
  ⟨(3015,3020),[70, 103]⟩,
  ⟨(3029,3054),[72]⟩,
  ⟨(3263,3274),[46]⟩,
  ⟨(3263,3279),[11]⟩,
  ⟨(3264,3273),[41]⟩,
  ⟨(3269,3273),[21]⟩,
  ⟨(3278,3307),[64, 84, 100]⟩,
  ⟨(3283,3307),[68]⟩,
  ⟨(3288,3297),[93]⟩,
  ⟨(3293,3297),[74]⟩,
  ⟨(3302,3331),[71, 104]⟩,
  ⟨(3307,3331),[58, 92]⟩,
  ⟨(3331,3355),[77, 98]⟩,
  ⟨(3547,3550),[42]⟩,
  ⟨(3561,3584),[81, 101]⟩,
  ⟨(3564,3576),[53]⟩,
  ⟨(3564,3581),[40]⟩,
  ⟨(3566,3574),[106]⟩,
  ⟨(3571,3574),[49]⟩,
  ⟨(3595,3598),[79]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2642
