module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1063
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 301), (276, 301), (264, 272), (276, 277), (276, 277), (276, 277), (275, 251), (281, 277), (348, 325), (276, 277), (276, 277), (300, 301), (276, 277), (276, 289), (276, 277)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1109),[3]⟩,
  ⟨(1115,1125),[6]⟩,
  ⟨(1116,1127),[12]⟩,
  ⟨(1130,1175),[0]⟩,
  ⟨(1168,1181),[28]⟩,
  ⟨(1404,1421),[25]⟩,
  ⟨(1404,1433),[26]⟩,
  ⟨(1648,1660),[29]⟩,
  ⟨(1673,1681),[15]⟩,
  ⟨(1703,1708),[18]⟩,
  ⟨(1722,1728),[32]⟩,
  ⟨(1740,1753),[7]⟩,
  ⟨(1919,1944),[17]⟩,
  ⟨(1920,1958),[40]⟩,
  ⟨(1925,1958),[42]⟩,
  ⟨(1937,1955),[46]⟩,
  ⟨(1937,1960),[49]⟩,
  ⟨(1955,1973),[5]⟩,
  ⟨(1956,1967),[34]⟩,
  ⟨(1960,1973),[2]⟩,
  ⟨(1961,1975),[21]⟩,
  ⟨(1961,1987),[30]⟩,
  ⟨(1968,1994),[11]⟩,
  ⟨(1973,1994),[9]⟩,
  ⟨(1992,2018),[16]⟩,
  ⟨(1997,2027),[24]⟩,
  ⟨(2009,2027),[27]⟩,
  ⟨(2011,2028),[47]⟩,
  ⟨(2011,2033),[50]⟩,
  ⟨(2028,2047),[4]⟩,
  ⟨(2030,2040),[35]⟩,
  ⟨(2033,2047),[1]⟩,
  ⟨(2202,2207),[33]⟩,
  ⟨(2225,2271),[36]⟩,
  ⟨(2260,2262),[22]⟩,
  ⟨(2292,2295),[44]⟩,
  ⟨(2328,2336),[19]⟩,
  ⟨(2476,2498),[14]⟩,
  ⟨(2510,2524),[37]⟩,
  ⟨(2534,2543),[41]⟩,
  ⟨(2534,2548),[43]⟩,
  ⟨(2549,2572),[13]⟩,
  ⟨(2551,2584),[20]⟩,
  ⟨(2563,2584),[31]⟩,
  ⟨(2570,2591),[10]⟩,
  ⟨(2570,2596),[8]⟩,
  ⟨(2584,2597),[38]⟩,
  ⟨(2771,2775),[45]⟩,
  ⟨(2772,2825),[39]⟩,
  ⟨(2813,2854),[48]⟩,
  ⟨(2876,2879),[51]⟩,
  ⟨(2885,2890),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1063
