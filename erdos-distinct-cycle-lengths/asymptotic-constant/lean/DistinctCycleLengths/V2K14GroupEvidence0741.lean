module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R741
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 267), (269, 266), (293, 289), (269, 266), (293, 289), (349, 342), (293, 289), (293, 289), (300, 295), (269, 266), (312, 306), (269, 266), (269, 266), (301, 297), (269, 266)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1110,1124),[3, 6]⟩,
  ⟨(1147,1163),[28]⟩,
  ⟨(1151,1168),[12]⟩,
  ⟨(1192,1211),[0]⟩,
  ⟨(1401,1420),[25]⟩,
  ⟨(1407,1426),[26]⟩,
  ⟨(1679,1701),[32]⟩,
  ⟨(1683,1706),[15, 18]⟩,
  ⟨(1724,1749),[7]⟩,
  ⟨(1749,1774),[29]⟩,
  ⟨(1915,1939),[27, 35]⟩,
  ⟨(1940,1964),[2, 5, 9, 11]⟩,
  ⟨(1954,1981),[47, 50]⟩,
  ⟨(1979,2006),[17, 21]⟩,
  ⟨(1985,2012),[30, 34]⟩,
  ⟨(2022,2051),[1, 4]⟩,
  ⟨(2024,2054),[40, 42, 46, 49]⟩,
  ⟨(2061,2093),[16, 24]⟩,
  ⟨(2215,2244),[22]⟩,
  ⟨(2252,2283),[44]⟩,
  ⟨(2281,2312),[33, 36]⟩,
  ⟨(2297,2331),[19]⟩,
  ⟨(2493,2525),[31, 38]⟩,
  ⟨(2532,2567),[41, 43]⟩,
  ⟨(2557,2592),[14]⟩,
  ⟨(2563,2598),[37]⟩,
  ⟨(2600,2637),[8, 10]⟩,
  ⟨(2639,2679),[13, 20]⟩,
  ⟨(2784,2821),[51]⟩,
  ⟨(2813,2850),[39]⟩,
  ⟨(2829,2869),[23]⟩,
  ⟨(2854,2894),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R741
