module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords1_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R2967
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(293, 292), (293, 292), (301, 300), (293, 292), (293, 292), (301, 300), (293, 292), (293, 292), (303, 300), (293, 292), (293, 292), (293, 292), (291, 292), (293, 292), (293, 292), (274, 276), (293, 292), (293, 292)]
def word : Nat → Nat := fun i => (masks1_21[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1444,1446),[63]⟩,
  ⟨(1452,1454),[33]⟩,
  ⟨(1460,1463),[51]⟩,
  ⟨(1460,1465),[6]⟩,
  ⟨(1468,1473),[0, 14, 56]⟩,
  ⟨(1476,1483),[1]⟩,
  ⟨(1736,1739),[12]⟩,
  ⟨(1744,1747),[62]⟩,
  ⟨(1744,1749),[24]⟩,
  ⟨(1752,1756),[96]⟩,
  ⟨(1752,1757),[2]⟩,
  ⟨(1760,1764),[50]⟩,
  ⟨(1760,1766),[20, 64, 85]⟩,
  ⟨(1760,1768),[15]⟩,
  ⟨(1768,1772),[28]⟩,
  ⟨(1776,1784),[58]⟩,
  ⟨(2028,2030),[49]⟩,
  ⟨(2028,2032),[4]⟩,
  ⟨(2044,2050),[10]⟩,
  ⟨(2044,2051),[65]⟩,
  ⟨(2052,2057),[29, 42, 83]⟩,
  ⟨(2052,2058),[3]⟩,
  ⟨(2320,2323),[107]⟩,
  ⟨(2328,2331),[35]⟩,
  ⟨(2328,2333),[5]⟩,
  ⟨(2336,2341),[32, 47]⟩,
  ⟨(2336,2342),[43]⟩,
  ⟨(2336,2343),[61]⟩,
  ⟨(2336,2344),[57]⟩,
  ⟨(2344,2350),[37]⟩,
  ⟨(2344,2352),[7]⟩,
  ⟨(2352,2360),[71]⟩,
  ⟨(2352,2362),[8, 79]⟩,
  ⟨(2620,2624),[108]⟩,
  ⟨(2620,2626),[13, 26, 70]⟩,
  ⟨(2620,2628),[16, 76]⟩,
  ⟨(2628,2632),[89]⟩,
  ⟨(2628,2634),[53]⟩,
  ⟨(2628,2635),[103]⟩,
  ⟨(2628,2636),[25]⟩,
  ⟨(2636,2643),[97]⟩,
  ⟨(2636,2644),[60]⟩,
  ⟨(2636,2645),[39]⟩,
  ⟨(2636,2647),[22, 80]⟩,
  ⟨(2644,2651),[36]⟩,
  ⟨(2644,2653),[21, 30, 77, 86, 98]⟩,
  ⟨(2644,2655),[59, 73]⟩,
  ⟨(2652,2663),[66]⟩,
  ⟨(2904,2909),[55]⟩,
  ⟨(2912,2917),[48, 88, 102]⟩,
  ⟨(2912,2919),[18, 93]⟩,
  ⟨(2920,2927),[82]⟩,
  ⟨(2920,2929),[17, 75]⟩,
  ⟨(2928,2935),[52]⟩,
  ⟨(2928,2936),[90]⟩,
  ⟨(2928,2937),[11, 68]⟩,
  ⟨(2928,2938),[31, 78]⟩,
  ⟨(2936,2944),[84]⟩,
  ⟨(2936,2946),[38, 104]⟩,
  ⟨(2936,2948),[67]⟩,
  ⟨(2944,2954),[44]⟩,
  ⟨(3196,3202),[101]⟩,
  ⟨(3204,3210),[41, 54, 94]⟩,
  ⟨(3204,3212),[87]⟩,
  ⟨(3212,3218),[34]⟩,
  ⟨(3212,3220),[19, 40, 105]⟩,
  ⟨(3212,3222),[69]⟩,
  ⟨(3220,3228),[46, 100]⟩,
  ⟨(3220,3231),[72]⟩,
  ⟨(3228,3237),[91]⟩,
  ⟨(3228,3239),[45]⟩,
  ⟨(3236,3249),[9]⟩,
  ⟨(3496,3507),[81]⟩,
  ⟨(3504,3511),[95]⟩,
  ⟨(3504,3513),[27]⟩,
  ⟨(3512,3521),[106]⟩,
  ⟨(3512,3526),[74]⟩,
  ⟨(3520,3532),[92]⟩,
  ⟨(3520,3534),[23]⟩,
  ⟨(3528,3540),[99]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R2967
