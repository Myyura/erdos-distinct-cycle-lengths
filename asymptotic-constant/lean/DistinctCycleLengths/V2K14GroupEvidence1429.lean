module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_15

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1429
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (281, 282), (266, 264), (281, 282), (281, 282), (281, 282), (289, 290), (293, 294), (263, 262), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_121[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1114,1116),[14]⟩,
  ⟨(1117,1118),[3]⟩,
  ⟨(1118,1120),[27]⟩,
  ⟨(1133,1134),[6]⟩,
  ⟨(1136,1140),[1]⟩,
  ⟨(1405,1410),[25]⟩,
  ⟨(1429,1434),[26]⟩,
  ⟨(1653,1654),[17]⟩,
  ⟨(1668,1672),[29]⟩,
  ⟨(1706,1712),[39]⟩,
  ⟨(1707,1710),[8]⟩,
  ⟨(1718,1724),[10]⟩,
  ⟨(1934,1936),[9]⟩,
  ⟨(1949,1954),[49]⟩,
  ⟨(1952,1956),[32]⟩,
  ⟨(1957,1962),[13]⟩,
  ⟨(1958,1960),[42]⟩,
  ⟨(1960,1964),[21]⟩,
  ⟨(1961,1966),[51]⟩,
  ⟨(1964,1968),[33]⟩,
  ⟨(1973,1978),[2]⟩,
  ⟨(1975,1982),[35]⟩,
  ⟨(1976,1980),[19]⟩,
  ⟨(1979,1986),[23]⟩,
  ⟨(1981,1986),[38]⟩,
  ⟨(1984,1988),[30]⟩,
  ⟨(1985,1990),[0]⟩,
  ⟨(1987,1994),[36]⟩,
  ⟨(1988,1992),[18]⟩,
  ⟨(1999,2006),[16]⟩,
  ⟨(2003,2010),[28]⟩,
  ⟨(2011,2018),[15]⟩,
  ⟨(2239,2242),[34]⟩,
  ⟨(2245,2250),[43]⟩,
  ⟨(2254,2260),[22]⟩,
  ⟨(2256,2264),[41]⟩,
  ⟨(2292,2300),[12]⟩,
  ⟨(2504,2508),[46]⟩,
  ⟨(2508,2512),[7]⟩,
  ⟨(2516,2520),[47]⟩,
  ⟨(2528,2532),[5]⟩,
  ⟨(2531,2538),[11]⟩,
  ⟨(2532,2536),[44]⟩,
  ⟨(2534,2540),[20]⟩,
  ⟨(2540,2544),[4]⟩,
  ⟨(2555,2562),[40]⟩,
  ⟨(2558,2564),[31]⟩,
  ⟨(2795,2802),[45]⟩,
  ⟨(2824,2832),[37]⟩,
  ⟨(2827,2834),[48]⟩,
  ⟨(2828,2836),[24]⟩,
  ⟨(2846,2856),[50]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1429
