module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R537
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(300, 301), (288, 286), (288, 289), (276, 277), (349, 348), (276, 277), (268, 270), (288, 286), (276, 277), (288, 286), (276, 277), (264, 265), (292, 293), (276, 277), (325, 326)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1108,1110),[6]⟩,
  ⟨(1126,1128),[28]⟩,
  ⟨(1145,1150),[0]⟩,
  ⟨(1204,1205),[3]⟩,
  ⟨(1213,1215),[12]⟩,
  ⟨(1427,1428),[26]⟩,
  ⟨(1433,1438),[25]⟩,
  ⟨(1717,1720),[7]⟩,
  ⟨(1720,1723),[15]⟩,
  ⟨(1721,1722),[29]⟩,
  ⟨(1745,1747),[18]⟩,
  ⟨(1757,1758),[32]⟩,
  ⟨(1928,1936),[24]⟩,
  ⟨(1952,1954),[49]⟩,
  ⟨(1960,1965),[34]⟩,
  ⟨(1972,1976),[16]⟩,
  ⟨(1980,1981),[1]⟩,
  ⟨(1994,1996),[42]⟩,
  ⟨(1997,2000),[46]⟩,
  ⟨(2009,2010),[50]⟩,
  ⟨(2013,2018),[17]⟩,
  ⟨(2017,2021),[9, 35]⟩,
  ⟨(2021,2023),[2, 27]⟩,
  ⟨(2040,2041),[40]⟩,
  ⟨(2054,2056),[21, 47]⟩,
  ⟨(2057,2059),[4]⟩,
  ⟨(2077,2081),[30]⟩,
  ⟨(2094,2099),[11]⟩,
  ⟨(2098,2101),[5]⟩,
  ⟨(2252,2255),[22]⟩,
  ⟨(2272,2277),[44]⟩,
  ⟨(2292,2293),[36]⟩,
  ⟨(2350,2354),[33]⟩,
  ⟨(2354,2357),[19]⟩,
  ⟨(2512,2519),[8]⟩,
  ⟨(2549,2554),[20]⟩,
  ⟨(2589,2590),[43]⟩,
  ⟨(2589,2597),[10]⟩,
  ⟨(2593,2594),[13]⟩,
  ⟨(2613,2615),[37]⟩,
  ⟨(2634,2636),[14, 41]⟩,
  ⟨(2670,2671),[38]⟩,
  ⟨(2673,2674),[31]⟩,
  ⟨(2804,2809),[51]⟩,
  ⟨(2861,2865),[23]⟩,
  ⟨(2865,2873),[45]⟩,
  ⟨(2922,2924),[39]⟩,
  ⟨(2929,2930),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R537
