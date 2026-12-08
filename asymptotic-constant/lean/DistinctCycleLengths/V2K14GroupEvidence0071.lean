module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R71
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (280, 281), (268, 266), (280, 281), (280, 281), (264, 263), (280, 281), (292, 293), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1109),[6]⟩,
  ⟨(1112,1114),[0]⟩,
  ⟨(1132,1133),[12]⟩,
  ⟨(1132,1136),[3, 28]⟩,
  ⟨(1408,1411),[26]⟩,
  ⟨(1408,1413),[25]⟩,
  ⟨(1660,1661),[7]⟩,
  ⟨(1680,1686),[32]⟩,
  ⟨(1684,1688),[29]⟩,
  ⟨(1704,1707),[15]⟩,
  ⟨(1704,1710),[18]⟩,
  ⟨(1932,1934),[16, 40]⟩,
  ⟨(1944,1946),[42]⟩,
  ⟨(1944,1949),[24, 46]⟩,
  ⟨(1956,1958),[34]⟩,
  ⟨(1956,1960),[17]⟩,
  ⟨(1956,1961),[49]⟩,
  ⟨(1968,1973),[4]⟩,
  ⟨(1968,1975),[47]⟩,
  ⟨(1980,1984),[11, 35]⟩,
  ⟨(1980,1985),[1, 30]⟩,
  ⟨(1980,1987),[21, 50]⟩,
  ⟨(1992,1996),[9]⟩,
  ⟨(1992,1999),[5, 27]⟩,
  ⟨(2004,2011),[2]⟩,
  ⟨(2232,2235),[36]⟩,
  ⟨(2232,2238),[33]⟩,
  ⟨(2252,2257),[44]⟩,
  ⟨(2256,2262),[19]⟩,
  ⟨(2276,2284),[22]⟩,
  ⟨(2504,2508),[13]⟩,
  ⟨(2516,2520),[10]⟩,
  ⟨(2516,2522),[41]⟩,
  ⟨(2516,2523),[20]⟩,
  ⟨(2528,2532),[8, 37]⟩,
  ⟨(2528,2534),[14, 43]⟩,
  ⟨(2552,2558),[38]⟩,
  ⟨(2564,2573),[31]⟩,
  ⟨(2780,2785),[39]⟩,
  ⟨(2804,2809),[45]⟩,
  ⟨(2824,2834),[51]⟩,
  ⟨(2828,2836),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R71
