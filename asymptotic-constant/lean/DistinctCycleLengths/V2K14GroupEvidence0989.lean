module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R989
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(233, 246), (293, 294), (281, 294), (293, 294), (315, 314), (317, 270), (293, 246), (300, 275), (266, 305), (281, 306), (293, 294), (317, 275), (281, 270), (261, 262), (257, 318)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1148),[28]⟩,
  ⟨(1109,1184),[6]⟩,
  ⟨(1122,1148),[12]⟩,
  ⟨(1133,1139),[0]⟩,
  ⟨(1153,1189),[3]⟩,
  ⟨(1409,1419),[25]⟩,
  ⟨(1410,1417),[26]⟩,
  ⟨(1669,1744),[18]⟩,
  ⟨(1673,1681),[15]⟩,
  ⟨(1677,1709),[29]⟩,
  ⟨(1697,1751),[32]⟩,
  ⟨(1731,1756),[7]⟩,
  ⟨(1916,2009),[27]⟩,
  ⟨(1922,2028),[24]⟩,
  ⟨(1928,2038),[35]⟩,
  ⟨(1930,1935),[2]⟩,
  ⟨(1931,2015),[34]⟩,
  ⟨(1933,1950),[5]⟩,
  ⟨(1936,2082),[49]⟩,
  ⟨(1942,1964),[9]⟩,
  ⟨(1945,1979),[11]⟩,
  ⟨(1946,1963),[1]⟩,
  ⟨(1959,1978),[17]⟩,
  ⟨(1961,1966),[4]⟩,
  ⟨(1975,2020),[30]⟩,
  ⟨(1989,1992),[16]⟩,
  ⟨(1995,2043),[50]⟩,
  ⟨(1999,2109),[46]⟩,
  ⟨(2003,2046),[42]⟩,
  ⟨(2022,2106),[47]⟩,
  ⟨(2032,2036),[21]⟩,
  ⟨(2066,2073),[40]⟩,
  ⟨(2189,2271),[44]⟩,
  ⟨(2194,2303),[22]⟩,
  ⟨(2280,2298),[33]⟩,
  ⟨(2291,2316),[19]⟩,
  ⟨(2294,2307),[36]⟩,
  ⟨(2467,2561),[8]⟩,
  ⟨(2482,2564),[10]⟩,
  ⟨(2496,2618),[37]⟩,
  ⟨(2519,2574),[31]⟩,
  ⟨(2531,2603),[38]⟩,
  ⟨(2535,2655),[20]⟩,
  ⟨(2545,2602),[43]⟩,
  ⟨(2572,2665),[41]⟩,
  ⟨(2586,2591),[14]⟩,
  ⟨(2602,2619),[13]⟩,
  ⟨(2790,2800),[45]⟩,
  ⟨(2792,2811),[51]⟩,
  ⟨(2841,2850),[23]⟩,
  ⟨(2854,2867),[48]⟩,
  ⟨(2896,2897),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R989
