module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1098
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 300), (280, 276), (316, 261), (256, 300), (256, 276), (268, 262), (280, 276), (352, 336), (268, 288), (280, 276), (280, 276), (280, 300), (280, 276), (280, 276), (288, 284)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1110),[0]⟩,
  ⟨(1113,1156),[6]⟩,
  ⟨(1113,1181),[12]⟩,
  ⟨(1144,1188),[3]⟩,
  ⟨(1176,1180),[28]⟩,
  ⟨(1408,1412),[25]⟩,
  ⟨(1413,1414),[26]⟩,
  ⟨(1620,1692),[32]⟩,
  ⟨(1671,1700),[7]⟩,
  ⟨(1704,1705),[18]⟩,
  ⟨(1710,1748),[29]⟩,
  ⟨(1749,1813),[15]⟩,
  ⟨(1900,1966),[46]⟩,
  ⟨(1908,2000),[47]⟩,
  ⟨(1915,1972),[16]⟩,
  ⟨(1925,2004),[17]⟩,
  ⟨(1927,1936),[40]⟩,
  ⟨(1936,1954),[24]⟩,
  ⟨(1954,1961),[4]⟩,
  ⟨(1963,2056),[42]⟩,
  ⟨(1964,1993),[5]⟩,
  ⟨(1973,2029),[11]⟩,
  ⟨(1975,2009),[34]⟩,
  ⟨(1981,2000),[27]⟩,
  ⟨(1992,2048),[21]⟩,
  ⟨(2002,2020),[49]⟩,
  ⟨(2002,2045),[30]⟩,
  ⟨(2009,2017),[35]⟩,
  ⟨(2028,2036),[50]⟩,
  ⟨(2033,2038),[1]⟩,
  ⟨(2048,2065),[2]⟩,
  ⟨(2057,2101),[9]⟩,
  ⟨(2188,2226),[33]⟩,
  ⟨(2249,2262),[19]⟩,
  ⟨(2253,2289),[44]⟩,
  ⟨(2271,2344),[36]⟩,
  ⟨(2337,2340),[22]⟩,
  ⟨(2504,2513),[41]⟩,
  ⟨(2515,2557),[10]⟩,
  ⟨(2520,2590),[20]⟩,
  ⟨(2549,2624),[43]⟩,
  ⟨(2551,2556),[13]⟩,
  ⟨(2561,2588),[14]⟩,
  ⟨(2563,2641),[37]⟩,
  ⟨(2588,2613),[31]⟩,
  ⟨(2597,2649),[38]⟩,
  ⟨(2599,2629),[8]⟩,
  ⟨(2784,2787),[39]⟩,
  ⟨(2787,2857),[45]⟩,
  ⟨(2813,2844),[51]⟩,
  ⟨(2862,2893),[48]⟩,
  ⟨(2881,2898),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1098
