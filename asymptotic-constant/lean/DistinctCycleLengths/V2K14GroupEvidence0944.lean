module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_17

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R944
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 272), (308, 312), (304, 308), (280, 284), (280, 284), (284, 282), (280, 284), (280, 284), (280, 284), (280, 284), (280, 284), (322, 305), (288, 296), (280, 284), (272, 272)]
def word : Nat → Nat := fun i => (masks0_143[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1134),[16]⟩,
  ⟨(1145,1154),[48]⟩,
  ⟨(1148,1152),[1]⟩,
  ⟨(1152,1160),[3]⟩,
  ⟨(1169,1170),[11]⟩,
  ⟨(1400,1420),[26]⟩,
  ⟨(1448,1458),[0]⟩,
  ⟨(1680,1704),[45]⟩,
  ⟨(1711,1718),[36]⟩,
  ⟨(1712,1718),[14]⟩,
  ⟨(1737,1746),[7]⟩,
  ⟨(1740,1768),[5]⟩,
  ⟨(1960,1988),[19]⟩,
  ⟨(1964,1986),[6, 42]⟩,
  ⟨(1976,1988),[15]⟩,
  ⟨(1980,1986),[2]⟩,
  ⟨(1988,2004),[27]⟩,
  ⟨(1992,2002),[4, 40]⟩,
  ⟨(1992,2012),[29]⟩,
  ⟨(1994,1997),[22]⟩,
  ⟨(1995,1998),[10]⟩,
  ⟨(2004,2028),[17]⟩,
  ⟨(2010,2021),[37]⟩,
  ⟨(2011,2026),[8]⟩,
  ⟨(2020,2052),[31]⟩,
  ⟨(2021,2026),[33]⟩,
  ⟨(2024,2050),[44]⟩,
  ⟨(2054,2061),[35]⟩,
  ⟨(2058,2059),[12, 47]⟩,
  ⟨(2244,2270),[32]⟩,
  ⟨(2256,2272),[41]⟩,
  ⟨(2295,2306),[34]⟩,
  ⟨(2304,2334),[18]⟩,
  ⟨(2334,2345),[9]⟩,
  ⟨(2548,2572),[20]⟩,
  ⟨(2556,2578),[46]⟩,
  ⟨(2574,2587),[51]⟩,
  ⟨(2581,2582),[23]⟩,
  ⟨(2586,2589),[24]⟩,
  ⟨(2587,2590),[13, 49]⟩,
  ⟨(2598,2605),[39]⟩,
  ⟨(2602,2603),[50]⟩,
  ⟨(2614,2629),[25]⟩,
  ⟨(2820,2838),[28]⟩,
  ⟨(2832,2854),[30]⟩,
  ⟨(2844,2880),[43]⟩,
  ⟨(2898,2911),[21, 38]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R944
