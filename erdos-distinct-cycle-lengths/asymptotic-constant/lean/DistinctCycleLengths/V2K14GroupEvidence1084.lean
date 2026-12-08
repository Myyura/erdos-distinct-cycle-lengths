module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1084
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 275), (269, 258), (317, 318), (297, 289), (281, 270), (305, 312), (317, 306), (321, 325), (244, 252), (269, 270), (299, 298), (269, 270), (269, 282), (301, 302), (269, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1135,1140),[0]⟩,
  ⟨(1135,1149),[28]⟩,
  ⟨(1152,1172),[6]⟩,
  ⟨(1161,1171),[12]⟩,
  ⟨(1166,1168),[3]⟩,
  ⟨(1404,1414),[26]⟩,
  ⟨(1407,1422),[25]⟩,
  ⟨(1661,1665),[32]⟩,
  ⟨(1673,1680),[7]⟩,
  ⟨(1677,1709),[18]⟩,
  ⟨(1777,1787),[15]⟩,
  ⟨(1782,1785),[29]⟩,
  ⟨(1919,1928),[47]⟩,
  ⟨(1920,1939),[27]⟩,
  ⟨(1939,1944),[35]⟩,
  ⟨(1940,1967),[50]⟩,
  ⟨(1943,1951),[4]⟩,
  ⟨(1963,1980),[5]⟩,
  ⟨(1980,1987),[11]⟩,
  ⟨(1988,1992),[30]⟩,
  ⟨(2004,2022),[16, 24]⟩,
  ⟨(2011,2013),[1]⟩,
  ⟨(2015,2037),[40, 46]⟩,
  ⟨(2024,2037),[21]⟩,
  ⟨(2025,2048),[2]⟩,
  ⟨(2034,2041),[17]⟩,
  ⟨(2040,2048),[34]⟩,
  ⟨(2048,2049),[9]⟩,
  ⟨(2049,2063),[42, 49]⟩,
  ⟨(2205,2210),[19]⟩,
  ⟨(2270,2286),[44]⟩,
  ⟨(2301,2308),[33]⟩,
  ⟨(2303,2315),[22]⟩,
  ⟨(2320,2325),[36]⟩,
  ⟨(2508,2513),[31]⟩,
  ⟨(2513,2532),[38]⟩,
  ⟨(2531,2562),[41]⟩,
  ⟨(2574,2579),[43]⟩,
  ⟨(2577,2587),[10]⟩,
  ⟨(2622,2628),[37]⟩,
  ⟨(2624,2634),[13, 20]⟩,
  ⟨(2636,2671),[14]⟩,
  ⟨(2645,2649),[8]⟩,
  ⟨(2802,2808),[51]⟩,
  ⟨(2816,2831),[23]⟩,
  ⟨(2841,2846),[39]⟩,
  ⟨(2850,2857),[48]⟩,
  ⟨(2917,2922),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1084
