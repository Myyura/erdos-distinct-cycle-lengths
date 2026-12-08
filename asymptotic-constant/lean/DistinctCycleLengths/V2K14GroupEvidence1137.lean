module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1137
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(258, 247), (318, 295), (294, 295), (294, 295), (270, 295), (294, 295), (262, 263), (294, 295), (270, 235), (270, 295), (314, 337), (294, 295), (286, 263), (294, 295), (246, 259)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1100,1132),[3]⟩,
  ⟨(1116,1136),[11]⟩,
  ⟨(1124,1186),[48]⟩,
  ⟨(1132,1140),[1]⟩,
  ⟨(1162,1172),[16]⟩,
  ⟨(1398,1415),[26]⟩,
  ⟨(1407,1414),[0]⟩,
  ⟨(1668,1674),[36]⟩,
  ⟨(1672,1712),[45]⟩,
  ⟨(1690,1696),[7]⟩,
  ⟨(1704,1724),[14]⟩,
  ⟨(1738,1756),[5]⟩,
  ⟨(1914,1931),[15]⟩,
  ⟨(1917,1958),[4]⟩,
  ⟨(1918,1925),[33]⟩,
  ⟨(1918,1949),[2]⟩,
  ⟨(1925,1942),[29]⟩,
  ⟨(1941,1946),[37]⟩,
  ⟨(1942,1947),[19]⟩,
  ⟨(1946,1965),[6]⟩,
  ⟨(1957,1998),[27]⟩,
  ⟨(1973,2002),[35]⟩,
  ⟨(1973,2026),[31]⟩,
  ⟨(1979,1998),[17]⟩,
  ⟨(1981,1998),[8]⟩,
  ⟨(1982,2011),[22]⟩,
  ⟨(1986,2029),[10]⟩,
  ⟨(1997,2026),[12]⟩,
  ⟨(2030,2107),[42]⟩,
  ⟨(2042,2059),[40]⟩,
  ⟨(2046,2075),[47]⟩,
  ⟨(2070,2075),[44]⟩,
  ⟨(2200,2216),[32]⟩,
  ⟨(2216,2220),[34]⟩,
  ⟨(2232,2286),[41]⟩,
  ⟨(2310,2340),[18]⟩,
  ⟨(2320,2328),[9]⟩,
  ⟨(2483,2546),[39]⟩,
  ⟨(2489,2542),[20]⟩,
  ⟨(2521,2526),[24]⟩,
  ⟨(2530,2539),[13]⟩,
  ⟨(2550,2617),[49]⟩,
  ⟨(2553,2582),[23]⟩,
  ⟨(2569,2610),[25]⟩,
  ⟨(2574,2617),[46]⟩,
  ⟨(2578,2633),[51]⟩,
  ⟨(2585,2590),[50]⟩,
  ⟨(2742,2768),[30]⟩,
  ⟨(2774,2776),[28]⟩,
  ⟨(2822,2836),[38]⟩,
  ⟨(2856,2924),[43]⟩,
  ⟨(2900,2904),[21]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1137
