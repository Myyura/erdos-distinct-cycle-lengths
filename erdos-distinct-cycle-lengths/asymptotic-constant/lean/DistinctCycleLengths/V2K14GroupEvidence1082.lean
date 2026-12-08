module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1082
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(252, 253), (285, 310), (285, 286), (285, 262), (309, 310), (309, 298), (285, 262), (285, 286), (273, 298), (285, 286), (297, 298), (261, 262), (285, 310), (285, 262), (285, 286)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1120),[6]⟩,
  ⟨(1128,1132),[28]⟩,
  ⟨(1143,1147),[12]⟩,
  ⟨(1144,1152),[0]⟩,
  ⟨(1164,1168),[3]⟩,
  ⟨(1409,1416),[26]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1680,1734),[29]⟩,
  ⟨(1689,1695),[15, 18]⟩,
  ⟨(1698,1740),[7]⟩,
  ⟨(1722,1728),[32]⟩,
  ⟨(1897,1938),[9]⟩,
  ⟨(1909,1962),[34]⟩,
  ⟨(1921,1962),[2]⟩,
  ⟨(1926,1933),[35]⟩,
  ⟨(1950,1957),[27]⟩,
  ⟨(1962,1969),[11]⟩,
  ⟨(1966,2007),[21]⟩,
  ⟨(1969,1974),[1]⟩,
  ⟨(1971,2026),[50]⟩,
  ⟨(1978,2031),[46]⟩,
  ⟨(1986,1993),[5]⟩,
  ⟨(1990,1995),[24]⟩,
  ⟨(1995,2002),[47]⟩,
  ⟨(1998,2041),[4]⟩,
  ⟨(2002,2007),[49]⟩,
  ⟨(2007,2014),[17]⟩,
  ⟨(2010,2053),[30]⟩,
  ⟨(2019,2062),[16]⟩,
  ⟨(2031,2074),[42]⟩,
  ⟨(2050,2055),[40]⟩,
  ⟨(2235,2243),[22]⟩,
  ⟨(2247,2255),[44]⟩,
  ⟨(2271,2315),[19]⟩,
  ⟨(2276,2280),[36]⟩,
  ⟨(2276,2328),[33]⟩,
  ⟨(2469,2520),[8]⟩,
  ⟨(2520,2577),[38]⟩,
  ⟨(2538,2589),[20]⟩,
  ⟨(2541,2544),[10]⟩,
  ⟨(2544,2601),[31]⟩,
  ⟨(2553,2556),[37]⟩,
  ⟨(2562,2601),[14]⟩,
  ⟨(2565,2622),[43]⟩,
  ⟨(2589,2598),[41]⟩,
  ⟨(2610,2613),[13]⟩,
  ⟨(2793,2803),[51]⟩,
  ⟨(2803,2853),[45]⟩,
  ⟨(2817,2863),[23]⟩,
  ⟨(2851,2853),[48]⟩,
  ⟨(2872,2874),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1082
