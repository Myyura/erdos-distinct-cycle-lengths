module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R536
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 302), (288, 284), (288, 290), (276, 278), (349, 347), (276, 278), (268, 272), (288, 284), (276, 278), (288, 284), (276, 278), (264, 266), (292, 294), (276, 278), (325, 327)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1112),[6]⟩,
  ⟨(1124,1128),[28]⟩,
  ⟨(1145,1155),[0]⟩,
  ⟨(1203,1205),[3]⟩,
  ⟨(1213,1217),[12]⟩,
  ⟨(1426,1428),[26]⟩,
  ⟨(1433,1443),[25]⟩,
  ⟨(1717,1723),[7]⟩,
  ⟨(1720,1726),[15]⟩,
  ⟨(1721,1723),[29]⟩,
  ⟨(1745,1749),[18]⟩,
  ⟨(1757,1759),[32]⟩,
  ⟨(1928,1944),[24]⟩,
  ⟨(1952,1956),[49]⟩,
  ⟨(1960,1970),[34]⟩,
  ⟨(1972,1980),[16]⟩,
  ⟨(1980,1982),[1]⟩,
  ⟨(1992,1996),[42]⟩,
  ⟨(1997,2003),[46]⟩,
  ⟨(2009,2011),[50]⟩,
  ⟨(2013,2023),[17]⟩,
  ⟨(2017,2025),[9, 35]⟩,
  ⟨(2021,2025),[2, 27]⟩,
  ⟨(2039,2041),[40]⟩,
  ⟨(2054,2058),[21, 47]⟩,
  ⟨(2057,2061),[4]⟩,
  ⟨(2073,2081),[30]⟩,
  ⟨(2094,2104),[11]⟩,
  ⟨(2098,2104),[5]⟩,
  ⟨(2252,2258),[22]⟩,
  ⟨(2272,2282),[44]⟩,
  ⟨(2291,2293),[36]⟩,
  ⟨(2350,2358),[33]⟩,
  ⟨(2354,2360),[19]⟩,
  ⟨(2512,2526),[8]⟩,
  ⟨(2549,2559),[20]⟩,
  ⟨(2589,2591),[43]⟩,
  ⟨(2589,2605),[10]⟩,
  ⟨(2593,2595),[13]⟩,
  ⟨(2613,2617),[37]⟩,
  ⟨(2634,2638),[14, 41]⟩,
  ⟨(2670,2672),[38]⟩,
  ⟨(2672,2674),[31]⟩,
  ⟨(2804,2814),[51]⟩,
  ⟨(2861,2869),[23]⟩,
  ⟨(2865,2881),[45]⟩,
  ⟨(2922,2926),[39]⟩,
  ⟨(2928,2930),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R536
