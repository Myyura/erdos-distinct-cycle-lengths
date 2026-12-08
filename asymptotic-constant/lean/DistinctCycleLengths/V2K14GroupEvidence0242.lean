module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R242
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(305, 306), (280, 281), (292, 290), (280, 281), (280, 281), (280, 279), (280, 281), (292, 293), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1130),[0]⟩,
  ⟨(1132,1133),[6]⟩,
  ⟨(1132,1136),[3, 28]⟩,
  ⟨(1157,1158),[12]⟩,
  ⟨(1408,1413),[25]⟩,
  ⟨(1425,1428),[26]⟩,
  ⟨(1680,1686),[32]⟩,
  ⟨(1700,1701),[7]⟩,
  ⟨(1700,1704),[29]⟩,
  ⟨(1705,1711),[18]⟩,
  ⟨(1729,1732),[15]⟩,
  ⟨(1960,1965),[24, 46]⟩,
  ⟨(1968,1975),[47]⟩,
  ⟨(1972,1974),[16, 40]⟩,
  ⟨(1972,1977),[49]⟩,
  ⟨(1980,1984),[17]⟩,
  ⟨(1980,1987),[21, 50]⟩,
  ⟨(1984,1986),[42]⟩,
  ⟨(1985,1990),[4]⟩,
  ⟨(1993,2000),[5, 27]⟩,
  ⟨(1997,1999),[34]⟩,
  ⟨(1997,2002),[1, 30]⟩,
  ⟨(2005,2009),[11, 35]⟩,
  ⟨(2005,2012),[2]⟩,
  ⟨(2017,2021),[9]⟩,
  ⟨(2248,2254),[33]⟩,
  ⟨(2272,2275),[36]⟩,
  ⟨(2273,2279),[19]⟩,
  ⟨(2277,2282),[44]⟩,
  ⟨(2277,2285),[22]⟩,
  ⟨(2532,2539),[20]⟩,
  ⟨(2540,2546),[41]⟩,
  ⟨(2544,2548),[13]⟩,
  ⟨(2552,2558),[14, 43]⟩,
  ⟨(2557,2561),[10]⟩,
  ⟨(2565,2574),[31]⟩,
  ⟨(2569,2573),[8, 37]⟩,
  ⟨(2577,2583),[38]⟩,
  ⟨(2820,2825),[39]⟩,
  ⟨(2825,2835),[51]⟩,
  ⟨(2845,2850),[45]⟩,
  ⟨(2845,2853),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R242
