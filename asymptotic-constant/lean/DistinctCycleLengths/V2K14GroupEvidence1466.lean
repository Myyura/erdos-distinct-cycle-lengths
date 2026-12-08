module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1466
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 271), (266, 267), (287, 290), (267, 270), (290, 294), (342, 347), (290, 293), (290, 293), (292, 296), (267, 269), (307, 309), (266, 269), (262, 267), (298, 299), (263, 266)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1109,1119),[6]⟩,
  ⟨(1109,1124),[3]⟩,
  ⟨(1147,1157),[28]⟩,
  ⟨(1151,1164),[12]⟩,
  ⟨(1187,1202),[0]⟩,
  ⟨(1396,1410),[25]⟩,
  ⟨(1409,1424),[26]⟩,
  ⟨(1676,1695),[32]⟩,
  ⟨(1680,1700),[15]⟩,
  ⟨(1686,1703),[18]⟩,
  ⟨(1716,1735),[7]⟩,
  ⟨(1750,1767),[29]⟩,
  ⟨(1909,1931),[35]⟩,
  ⟨(1912,1932),[27]⟩,
  ⟨(1933,1956),[11]⟩,
  ⟨(1936,1957),[5]⟩,
  ⟨(1938,1958),[9]⟩,
  ⟨(1941,1959),[2]⟩,
  ⟨(1947,1969),[50]⟩,
  ⟨(1952,1973),[47]⟩,
  ⟨(1973,1991),[17]⟩,
  ⟨(1981,2000),[21]⟩,
  ⟨(1984,2008),[30]⟩,
  ⟨(1986,2009),[34]⟩,
  ⟨(2017,2041),[4]⟩,
  ⟨(2021,2042),[42]⟩,
  ⟨(2022,2043),[1]⟩,
  ⟨(2024,2047),[49]⟩,
  ⟨(2026,2046),[40]⟩,
  ⟨(2029,2051),[46]⟩,
  ⟨(2054,2075),[16]⟩,
  ⟨(2057,2080),[24]⟩,
  ⟨(2215,2239),[22]⟩,
  ⟨(2247,2271),[44]⟩,
  ⟨(2279,2300),[36]⟩,
  ⟨(2279,2305),[33]⟩,
  ⟨(2293,2319),[19]⟩,
  ⟨(2484,2515),[38]⟩,
  ⟨(2487,2516),[31]⟩,
  ⟨(2524,2550),[43]⟩,
  ⟨(2529,2554),[41]⟩,
  ⟨(2558,2581),[14]⟩,
  ⟨(2561,2593),[37]⟩,
  ⟨(2594,2626),[10]⟩,
  ⟨(2599,2628),[8]⟩,
  ⟨(2639,2665),[13]⟩,
  ⟨(2642,2670),[20]⟩,
  ⟨(2782,2810),[51]⟩,
  ⟨(2808,2838),[39]⟩,
  ⟨(2822,2855),[23]⟩,
  ⟨(2850,2881),[45]⟩,
  ⟨(2856,2884),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1466
