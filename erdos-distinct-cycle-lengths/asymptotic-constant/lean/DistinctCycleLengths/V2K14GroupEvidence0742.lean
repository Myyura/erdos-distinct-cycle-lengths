module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R742
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(267, 272), (266, 270), (289, 294), (266, 270), (289, 294), (342, 347), (289, 294), (289, 294), (295, 300), (266, 270), (306, 310), (266, 270), (266, 270), (297, 302), (266, 270)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1128),[3, 6]⟩,
  ⟨(1147,1166),[28]⟩,
  ⟨(1151,1170),[12]⟩,
  ⟨(1192,1211),[0]⟩,
  ⟨(1401,1422),[25]⟩,
  ⟨(1407,1429),[26]⟩,
  ⟨(1679,1706),[32]⟩,
  ⟨(1683,1710),[15, 18]⟩,
  ⟨(1724,1751),[7]⟩,
  ⟨(1749,1777),[29]⟩,
  ⟨(1915,1946),[27, 35]⟩,
  ⟨(1940,1972),[2, 5, 9, 11]⟩,
  ⟨(1954,1984),[47, 50]⟩,
  ⟨(1979,2010),[17, 21]⟩,
  ⟨(1985,2017),[30, 34]⟩,
  ⟨(2022,2055),[1, 4]⟩,
  ⟨(2024,2055),[40, 42, 46, 49]⟩,
  ⟨(2061,2093),[16, 24]⟩,
  ⟨(2215,2250),[22]⟩,
  ⟨(2252,2288),[44]⟩,
  ⟨(2281,2317),[33, 36]⟩,
  ⟨(2297,2333),[19]⟩,
  ⟨(2493,2534),[31, 38]⟩,
  ⟨(2532,2572),[41, 43]⟩,
  ⟨(2557,2598),[14]⟩,
  ⟨(2563,2605),[37]⟩,
  ⟨(2600,2643),[8, 10]⟩,
  ⟨(2639,2681),[13, 20]⟩,
  ⟨(2784,2828),[51]⟩,
  ⟨(2813,2857),[39]⟩,
  ⟨(2829,2873),[23]⟩,
  ⟨(2854,2899),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R742
