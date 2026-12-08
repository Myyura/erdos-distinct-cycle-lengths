module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1158
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(223, 224), (307, 296), (295, 320), (297, 294), (291, 320), (295, 296), (295, 296), (295, 296), (295, 284), (300, 279), (292, 293), (295, 320), (271, 284), (271, 248), (258, 269)]
def word : Nat → Nat := fun i => (masks0_147[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1160),[6]⟩,
  ⟨(1137,1145),[41]⟩,
  ⟨(1153,1157),[17]⟩,
  ⟨(1154,1158),[1]⟩,
  ⟨(1168,1196),[3]⟩,
  ⟨(1410,1413),[26]⟩,
  ⟨(1414,1417),[9]⟩,
  ⟨(1670,1764),[10]⟩,
  ⟨(1678,1688),[8]⟩,
  ⟨(1703,1709),[43]⟩,
  ⟨(1708,1714),[31]⟩,
  ⟨(1779,1785),[14]⟩,
  ⟨(1904,1949),[5]⟩,
  ⟨(1925,1970),[16]⟩,
  ⟨(1934,1971),[4]⟩,
  ⟨(1937,1940),[2]⟩,
  ⟨(1955,1992),[15]⟩,
  ⟨(1959,1970),[0]⟩,
  ⟨(1966,2009),[40]⟩,
  ⟨(1969,1988),[30]⟩,
  ⟨(1970,1983),[28]⟩,
  ⟨(1973,1978),[44]⟩,
  ⟨(1977,2006),[25]⟩,
  ⟨(1992,2021),[13]⟩,
  ⟨(2013,2042),[23]⟩,
  ⟨(2016,2043),[47]⟩,
  ⟨(2019,2022),[38]⟩,
  ⟨(2026,2079),[7]⟩,
  ⟨(2044,2089),[37]⟩,
  ⟨(2055,2058),[36]⟩,
  ⟨(2065,2086),[46]⟩,
  ⟨(2080,2125),[34]⟩,
  ⟨(2223,2243),[48]⟩,
  ⟨(2242,2282),[12]⟩,
  ⟨(2274,2278),[33]⟩,
  ⟨(2281,2353),[20]⟩,
  ⟨(2336,2340),[27]⟩,
  ⟨(2503,2526),[19]⟩,
  ⟨(2533,2548),[18, 45]⟩,
  ⟨(2536,2569),[42]⟩,
  ⟨(2539,2548),[32]⟩,
  ⟨(2589,2668),[24]⟩,
  ⟨(2604,2683),[11]⟩,
  ⟨(2620,2621),[50]⟩,
  ⟨(2625,2704),[21]⟩,
  ⟨(2643,2690),[49]⟩,
  ⟨(2794,2812),[39]⟩,
  ⟨(2797,2827),[51]⟩,
  ⟨(2842,2904),[35]⟩,
  ⟨(2853,2871),[22]⟩,
  ⟨(2902,2904),[29]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1158
