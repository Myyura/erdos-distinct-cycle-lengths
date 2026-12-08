module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R37
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(233, 246), (293, 294), (293, 294), (293, 294), (291, 290), (293, 294), (293, 294), (293, 294), (285, 286), (293, 294), (293, 294), (293, 294), (281, 270), (261, 262), (293, 294)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1124),[12]⟩,
  ⟨(1132,1136),[28]⟩,
  ⟨(1148,1158),[3]⟩,
  ⟨(1164,1168),[0]⟩,
  ⟨(1172,1176),[6]⟩,
  ⟨(1405,1422),[26]⟩,
  ⟨(1414,1421),[25]⟩,
  ⟨(1686,1692),[15]⟩,
  ⟨(1696,1704),[32]⟩,
  ⟨(1696,1712),[18]⟩,
  ⟨(1726,1732),[29]⟩,
  ⟨(1750,1756),[7]⟩,
  ⟨(1937,1942),[4]⟩,
  ⟨(1945,1950),[5, 11]⟩,
  ⟨(1951,1970),[1]⟩,
  ⟨(1959,1978),[2, 9]⟩,
  ⟨(1977,1982),[30]⟩,
  ⟨(1983,2002),[27, 35]⟩,
  ⟨(1991,2010),[34]⟩,
  ⟨(1994,1999),[16, 24]⟩,
  ⟨(2002,2007),[17]⟩,
  ⟨(2017,2022),[21]⟩,
  ⟨(2026,2031),[50]⟩,
  ⟨(2034,2039),[42, 49]⟩,
  ⟨(2041,2046),[47]⟩,
  ⟨(2049,2054),[40, 46]⟩,
  ⟨(2232,2240),[44]⟩,
  ⟨(2272,2280),[22]⟩,
  ⟨(2274,2292),[19]⟩,
  ⟨(2292,2298),[33]⟩,
  ⟨(2312,2320),[36]⟩,
  ⟨(2523,2530),[10]⟩,
  ⟨(2537,2558),[8]⟩,
  ⟨(2555,2562),[31, 38]⟩,
  ⟨(2563,2570),[37]⟩,
  ⟨(2595,2602),[13, 20]⟩,
  ⟨(2603,2610),[14]⟩,
  ⟨(2614,2617),[43]⟩,
  ⟨(2627,2634),[41]⟩,
  ⟨(2818,2828),[51]⟩,
  ⟨(2826,2836),[45]⟩,
  ⟨(2836,2856),[48]⟩,
  ⟨(2850,2860),[23]⟩,
  ⟨(2880,2884),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R37
