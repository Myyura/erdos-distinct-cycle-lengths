module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R244
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(307, 307), (282, 283), (287, 287), (282, 283), (282, 283), (278, 277), (282, 283), (295, 295), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (291, 291)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1133,1134),[0]⟩,
  ⟨(1133,1136),[6]⟩,
  ⟨(1141,1144),[3, 28]⟩,
  ⟨(1158,1160),[12]⟩,
  ⟨(1419,1423),[25]⟩,
  ⟨(1431,1433),[26]⟩,
  ⟨(1692,1698),[32]⟩,
  ⟨(1702,1704),[7]⟩,
  ⟨(1710,1712),[29]⟩,
  ⟨(1717,1722),[18]⟩,
  ⟨(1735,1738),[15]⟩,
  ⟨(1970,1975),[24, 46]⟩,
  ⟨(1975,1979),[16, 40]⟩,
  ⟨(1983,1987),[49]⟩,
  ⟨(1983,1989),[47]⟩,
  ⟨(1988,1991),[42]⟩,
  ⟨(1988,1993),[17]⟩,
  ⟨(1995,1999),[4]⟩,
  ⟨(1996,2001),[21, 50]⟩,
  ⟨(2000,2003),[34]⟩,
  ⟨(2008,2011),[1, 30]⟩,
  ⟨(2008,2013),[5, 27]⟩,
  ⟨(2013,2017),[11, 35]⟩,
  ⟨(2021,2025),[2]⟩,
  ⟨(2026,2029),[9]⟩,
  ⟨(2261,2266),[33]⟩,
  ⟨(2279,2282),[36]⟩,
  ⟨(2286,2290),[19]⟩,
  ⟨(2286,2292),[44]⟩,
  ⟨(2294,2300),[22]⟩,
  ⟨(2547,2553),[20]⟩,
  ⟨(2552,2557),[13]⟩,
  ⟨(2552,2559),[41]⟩,
  ⟨(2564,2569),[10]⟩,
  ⟨(2565,2571),[14, 43]⟩,
  ⟨(2577,2581),[8, 37]⟩,
  ⟨(2585,2591),[31]⟩,
  ⟨(2590,2595),[38]⟩,
  ⟨(2830,2836),[39]⟩,
  ⟨(2845,2854),[51]⟩,
  ⟨(2855,2860),[45]⟩,
  ⟨(2863,2868),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R244
