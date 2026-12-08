module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R70
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (281, 282), (266, 264), (281, 282), (281, 282), (263, 262), (281, 282), (293, 294), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (289, 290)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1109,1110),[6]⟩,
  ⟨(1114,1116),[0]⟩,
  ⟨(1133,1134),[12]⟩,
  ⟨(1136,1140),[3, 28]⟩,
  ⟨(1411,1414),[26]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1661,1662),[7]⟩,
  ⟨(1686,1692),[32]⟩,
  ⟨(1688,1692),[29]⟩,
  ⟨(1707,1710),[15]⟩,
  ⟨(1710,1716),[18]⟩,
  ⟨(1934,1936),[16, 40]⟩,
  ⟨(1946,1948),[42]⟩,
  ⟨(1949,1954),[24, 46]⟩,
  ⟨(1958,1960),[34]⟩,
  ⟨(1960,1964),[17]⟩,
  ⟨(1961,1966),[49]⟩,
  ⟨(1973,1978),[4]⟩,
  ⟨(1975,1982),[47]⟩,
  ⟨(1984,1988),[11, 35]⟩,
  ⟨(1985,1990),[1, 30]⟩,
  ⟨(1987,1994),[21, 50]⟩,
  ⟨(1996,2000),[9]⟩,
  ⟨(1999,2006),[5, 27]⟩,
  ⟨(2011,2018),[2]⟩,
  ⟨(2235,2238),[36]⟩,
  ⟨(2238,2244),[33]⟩,
  ⟨(2257,2262),[44]⟩,
  ⟨(2262,2268),[19]⟩,
  ⟨(2284,2292),[22]⟩,
  ⟨(2508,2512),[13]⟩,
  ⟨(2520,2524),[10]⟩,
  ⟨(2522,2528),[41]⟩,
  ⟨(2523,2530),[20]⟩,
  ⟨(2532,2536),[8, 37]⟩,
  ⟨(2534,2540),[14, 43]⟩,
  ⟨(2558,2564),[38]⟩,
  ⟨(2573,2582),[31]⟩,
  ⟨(2785,2790),[39]⟩,
  ⟨(2809,2814),[45]⟩,
  ⟨(2834,2844),[51]⟩,
  ⟨(2836,2844),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R70
