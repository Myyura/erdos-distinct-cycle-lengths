module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1313
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(302, 302), (277, 278), (282, 282), (277, 278), (277, 278), (273, 273), (277, 278), (290, 290), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (277, 278), (286, 286)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1113,1115),[0]⟩,
  ⟨(1113,1116),[6]⟩,
  ⟨(1121,1124),[3, 28]⟩,
  ⟨(1138,1140),[12]⟩,
  ⟨(1394,1398),[25]⟩,
  ⟨(1406,1409),[26]⟩,
  ⟨(1662,1668),[32]⟩,
  ⟨(1672,1675),[7]⟩,
  ⟨(1680,1683),[29]⟩,
  ⟨(1687,1692),[18]⟩,
  ⟨(1705,1708),[15]⟩,
  ⟨(1935,1941),[24, 46]⟩,
  ⟨(1940,1945),[16, 40]⟩,
  ⟨(1948,1953),[49]⟩,
  ⟨(1948,1954),[47]⟩,
  ⟨(1953,1957),[42]⟩,
  ⟨(1953,1958),[17]⟩,
  ⟨(1960,1965),[4]⟩,
  ⟨(1961,1966),[21, 50]⟩,
  ⟨(1965,1969),[34]⟩,
  ⟨(1973,1977),[1, 30]⟩,
  ⟨(1973,1978),[5, 27]⟩,
  ⟨(1978,1982),[11, 35]⟩,
  ⟨(1986,1990),[2]⟩,
  ⟨(1991,1994),[9]⟩,
  ⟨(2221,2227),[33]⟩,
  ⟨(2239,2243),[36]⟩,
  ⟨(2246,2251),[19]⟩,
  ⟨(2246,2252),[44]⟩,
  ⟨(2254,2260),[22]⟩,
  ⟨(2502,2509),[20]⟩,
  ⟨(2507,2513),[13]⟩,
  ⟨(2507,2514),[41]⟩,
  ⟨(2519,2525),[10]⟩,
  ⟨(2520,2526),[14, 43]⟩,
  ⟨(2532,2537),[8, 37]⟩,
  ⟨(2540,2546),[31]⟩,
  ⟨(2545,2550),[38]⟩,
  ⟨(2780,2787),[39]⟩,
  ⟨(2795,2804),[51]⟩,
  ⟨(2805,2811),[45]⟩,
  ⟨(2813,2819),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1313
