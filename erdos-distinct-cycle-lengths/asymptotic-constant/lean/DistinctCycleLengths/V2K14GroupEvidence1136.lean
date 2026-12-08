module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1136
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(258, 247), (318, 295), (294, 295), (294, 295), (270, 295), (294, 295), (262, 263), (304, 295), (270, 235), (275, 290), (309, 332), (294, 295), (286, 263), (304, 305), (246, 259)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1132),[3]⟩,
  ⟨(1116,1146),[11]⟩,
  ⟨(1124,1176),[48]⟩,
  ⟨(1142,1150),[1]⟩,
  ⟨(1167,1177),[16]⟩,
  ⟨(1407,1414),[0]⟩,
  ⟨(1410,1413),[26]⟩,
  ⟨(1679,1683),[36]⟩,
  ⟨(1682,1702),[45]⟩,
  ⟨(1690,1706),[7]⟩,
  ⟨(1699,1719),[14]⟩,
  ⟨(1748,1766),[5]⟩,
  ⟨(1909,1926),[15]⟩,
  ⟨(1917,1958),[4]⟩,
  ⟨(1920,1923),[33]⟩,
  ⟨(1920,1957),[29]⟩,
  ⟨(1928,1959),[2]⟩,
  ⟨(1936,1951),[37]⟩,
  ⟨(1937,1942),[19]⟩,
  ⟨(1956,1975),[6]⟩,
  ⟨(1962,2023),[27]⟩,
  ⟨(1978,2017),[35]⟩,
  ⟨(1978,2051),[31]⟩,
  ⟨(1981,2008),[8]⟩,
  ⟨(1984,2003),[17]⟩,
  ⟨(1987,2006),[22]⟩,
  ⟨(1997,2036),[12]⟩,
  ⟨(2006,2039),[10]⟩,
  ⟨(2046,2065),[47]⟩,
  ⟨(2049,2052),[40]⟩,
  ⟨(2050,2107),[42]⟩,
  ⟨(2065,2080),[44]⟩,
  ⟨(2205,2241),[32]⟩,
  ⟨(2211,2225),[34]⟩,
  ⟨(2242,2276),[41]⟩,
  ⟨(2305,2335),[18]⟩,
  ⟨(2338,2340),[9]⟩,
  ⟨(2488,2561),[39]⟩,
  ⟨(2494,2547),[20]⟩,
  ⟨(2516,2531),[24]⟩,
  ⟨(2549,2550),[13]⟩,
  ⟨(2558,2597),[23]⟩,
  ⟨(2560,2617),[49]⟩,
  ⟨(2574,2625),[25]⟩,
  ⟨(2575,2590),[50]⟩,
  ⟨(2588,2633),[51]⟩,
  ⟨(2594,2617),[46]⟩,
  ⟨(2737,2783),[30]⟩,
  ⟨(2779,2801),[28]⟩,
  ⟨(2817,2841),[38]⟩,
  ⟨(2876,2924),[43]⟩,
  ⟨(2895,2909),[21]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0xfffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 52 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0xfffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 52 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1136
