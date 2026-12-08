module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R38
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(246, 259), (294, 295), (294, 295), (294, 295), (290, 289), (294, 295), (294, 295), (294, 295), (286, 287), (294, 295), (294, 295), (294, 295), (270, 259), (262, 263), (294, 295)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1138),[12]⟩,
  ⟨(1136,1140),[28]⟩,
  ⟨(1138,1148),[3]⟩,
  ⟨(1168,1172),[0]⟩,
  ⟨(1176,1180),[6]⟩,
  ⟨(1407,1414),[25]⟩,
  ⟨(1422,1439),[26]⟩,
  ⟨(1688,1696),[32]⟩,
  ⟨(1692,1698),[15]⟩,
  ⟨(1712,1728),[18]⟩,
  ⟨(1732,1738),[29]⟩,
  ⟨(1756,1762),[7]⟩,
  ⟨(1942,1947),[4]⟩,
  ⟨(1950,1955),[5, 11]⟩,
  ⟨(1970,1989),[1]⟩,
  ⟨(1978,1997),[2, 9]⟩,
  ⟨(1982,1987),[30]⟩,
  ⟨(1989,1994),[16, 24]⟩,
  ⟨(1997,2002),[17]⟩,
  ⟨(2002,2021),[27, 35]⟩,
  ⟨(2010,2029),[34]⟩,
  ⟨(2021,2026),[50]⟩,
  ⟨(2022,2027),[21]⟩,
  ⟨(2029,2034),[42, 49]⟩,
  ⟨(2046,2051),[47]⟩,
  ⟨(2054,2059),[40, 46]⟩,
  ⟨(2240,2248),[44]⟩,
  ⟨(2280,2288),[22]⟩,
  ⟨(2286,2292),[33]⟩,
  ⟨(2292,2310),[19]⟩,
  ⟨(2320,2328),[36]⟩,
  ⟨(2530,2537),[10]⟩,
  ⟨(2558,2579),[8]⟩,
  ⟨(2562,2569),[31, 38]⟩,
  ⟨(2570,2577),[37]⟩,
  ⟨(2602,2609),[13, 20]⟩,
  ⟨(2610,2617),[14]⟩,
  ⟨(2611,2614),[43]⟩,
  ⟨(2634,2641),[41]⟩,
  ⟨(2828,2838),[51]⟩,
  ⟨(2836,2846),[45]⟩,
  ⟨(2856,2876),[48]⟩,
  ⟨(2860,2870),[23]⟩,
  ⟨(2876,2880),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R38
