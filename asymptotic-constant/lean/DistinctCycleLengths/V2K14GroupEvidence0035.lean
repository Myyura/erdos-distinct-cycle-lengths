module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R35
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(264, 271), (264, 268), (288, 292), (264, 268), (288, 292), (348, 339), (288, 292), (288, 292), (296, 296), (264, 268), (312, 304), (264, 268), (264, 268), (296, 300), (264, 268)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1104,1120),[3, 6]⟩,
  ⟨(1144,1156),[28]⟩,
  ⟨(1152,1159),[12]⟩,
  ⟨(1195,1196),[0]⟩,
  ⟨(1400,1408),[25]⟩,
  ⟨(1404,1414),[26]⟩,
  ⟨(1672,1692),[32]⟩,
  ⟨(1680,1695),[15, 18]⟩,
  ⟨(1724,1731),[7]⟩,
  ⟨(1748,1759),[29]⟩,
  ⟨(1904,1931),[27, 35]⟩,
  ⟨(1928,1959),[2, 5, 9, 11]⟩,
  ⟨(1952,1964),[47, 50]⟩,
  ⟨(1976,1992),[17, 21]⟩,
  ⟨(1980,1998),[30, 34]⟩,
  ⟨(2020,2034),[1, 4]⟩,
  ⟨(2028,2031),[40, 42, 46, 49]⟩,
  ⟨(2067,2068),[16, 24]⟩,
  ⟨(2208,2231),[22]⟩,
  ⟨(2248,2267),[44]⟩,
  ⟨(2276,2295),[33, 36]⟩,
  ⟨(2300,2306),[19]⟩,
  ⟨(2480,2515),[31, 38]⟩,
  ⟨(2528,2548),[41, 43]⟩,
  ⟨(2552,2576),[14]⟩,
  ⟨(2556,2582),[37]⟩,
  ⟨(2596,2618),[8, 10]⟩,
  ⟨(2644,2651),[13, 20]⟩,
  ⟨(2776,2803),[51]⟩,
  ⟨(2804,2831),[39]⟩,
  ⟨(2828,2842),[23]⟩,
  ⟨(2852,2870),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R35
