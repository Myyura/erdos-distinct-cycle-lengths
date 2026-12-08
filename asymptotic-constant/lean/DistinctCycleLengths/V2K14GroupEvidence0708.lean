module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R708
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (280, 281), (292, 290), (280, 281), (280, 281), (280, 279), (280, 281), (292, 293), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1130),[0]⟩,
  ⟨(1132,1133),[6]⟩,
  ⟨(1132,1136),[3, 28]⟩,
  ⟨(1156,1157),[12]⟩,
  ⟨(1408,1413),[25]⟩,
  ⟨(1424,1427),[26]⟩,
  ⟨(1680,1686),[32]⟩,
  ⟨(1700,1701),[7]⟩,
  ⟨(1700,1704),[29]⟩,
  ⟨(1704,1710),[18]⟩,
  ⟨(1728,1731),[15]⟩,
  ⟨(1960,1965),[24, 46]⟩,
  ⟨(1968,1975),[47]⟩,
  ⟨(1972,1974),[16, 40]⟩,
  ⟨(1972,1977),[49]⟩,
  ⟨(1980,1984),[17]⟩,
  ⟨(1980,1987),[21, 50]⟩,
  ⟨(1984,1986),[42]⟩,
  ⟨(1984,1989),[4]⟩,
  ⟨(1992,1999),[5, 27]⟩,
  ⟨(1996,1998),[34]⟩,
  ⟨(1996,2001),[1, 30]⟩,
  ⟨(2004,2008),[11, 35]⟩,
  ⟨(2004,2011),[2]⟩,
  ⟨(2016,2020),[9]⟩,
  ⟨(2248,2254),[33]⟩,
  ⟨(2272,2275),[36]⟩,
  ⟨(2272,2278),[19]⟩,
  ⟨(2276,2281),[44]⟩,
  ⟨(2276,2284),[22]⟩,
  ⟨(2532,2539),[20]⟩,
  ⟨(2540,2546),[41]⟩,
  ⟨(2544,2548),[13]⟩,
  ⟨(2552,2558),[14, 43]⟩,
  ⟨(2556,2560),[10]⟩,
  ⟨(2564,2573),[31]⟩,
  ⟨(2568,2572),[8, 37]⟩,
  ⟨(2576,2582),[38]⟩,
  ⟨(2820,2825),[39]⟩,
  ⟨(2824,2834),[51]⟩,
  ⟨(2844,2849),[45]⟩,
  ⟨(2844,2852),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R708
