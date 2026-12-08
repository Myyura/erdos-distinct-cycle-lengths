module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_18

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1652
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(275, 260), (293, 306), (282, 293), (308, 307), (289, 295), (296, 298), (287, 239), (303, 286), (283, 258), (281, 305), (275, 266), (299, 290), (271, 270), (304, 295), (323, 296)]
def word : Nat → Nat := fun i => (masks0_150[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1092,1150),[35]⟩,
  ⟨(1128,1131),[3]⟩,
  ⟨(1137,1181),[23]⟩,
  ⟨(1152,1202),[28]⟩,
  ⟨(1184,1223),[0]⟩,
  ⟨(1388,1448),[19]⟩,
  ⟨(1394,1456),[1]⟩,
  ⟨(1649,1733),[42]⟩,
  ⟨(1684,1740),[7]⟩,
  ⟨(1694,1721),[31]⟩,
  ⟨(1725,1773),[4]⟩,
  ⟨(1749,1798),[24]⟩,
  ⟨(1939,2030),[22]⟩,
  ⟨(1941,2029),[21]⟩,
  ⟨(1960,2030),[26]⟩,
  ⟨(1964,2032),[50]⟩,
  ⟨(1964,2063),[2]⟩,
  ⟨(1973,2008),[41]⟩,
  ⟨(1975,2007),[40]⟩,
  ⟨(1979,2034),[15]⟩,
  ⟨(1980,2025),[18]⟩,
  ⟨(1981,2033),[14]⟩,
  ⟨(1985,2063),[6]⟩,
  ⟨(1989,2065),[34]⟩,
  ⟨(1993,2079),[13]⟩,
  ⟨(1994,2008),[45]⟩,
  ⟨(2005,2034),[5]⟩,
  ⟨(2008,2032),[36]⟩,
  ⟨(2009,2036),[33]⟩,
  ⟨(2010,2044),[29]⟩,
  ⟨(2013,2050),[12]⟩,
  ⟨(2014,2058),[8]⟩,
  ⟨(2203,2282),[10]⟩,
  ⟨(2241,2323),[16]⟩,
  ⟨(2261,2350),[43]⟩,
  ⟨(2290,2348),[27]⟩,
  ⟨(2315,2339),[32]⟩,
  ⟨(2552,2607),[25]⟩,
  ⟨(2555,2618),[48]⟩,
  ⟨(2556,2609),[49]⟩,
  ⟨(2557,2617),[47]⟩,
  ⟨(2578,2639),[37]⟩,
  ⟨(2580,2651),[30]⟩,
  ⟨(2584,2665),[9]⟩,
  ⟨(2585,2586),[44]⟩,
  ⟨(2599,2639),[39]⟩,
  ⟨(2610,2619),[38]⟩,
  ⟨(2760,2865),[20]⟩,
  ⟨(2797,2927),[11]⟩,
  ⟨(2802,2900),[46]⟩,
  ⟨(2853,2940),[17]⟩,
  ⟨(2880,2914),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1652
