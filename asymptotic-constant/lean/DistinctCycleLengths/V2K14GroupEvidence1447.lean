module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1447
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(274, 272), (270, 266), (290, 286), (270, 269), (297, 296), (351, 348), (293, 292), (294, 294), (302, 301), (272, 271), (308, 304), (270, 267), (272, 270), (301, 298), (270, 268)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1111,1123),[6]⟩,
  ⟨(1129,1133),[3]⟩,
  ⟨(1158,1169),[12]⟩,
  ⟨(1164,1169),[28]⟩,
  ⟨(1209,1216),[0]⟩,
  ⟨(1407,1421),[25]⟩,
  ⟨(1426,1437),[26]⟩,
  ⟨(1695,1708),[15]⟩,
  ⟨(1697,1712),[18]⟩,
  ⟨(1705,1714),[32]⟩,
  ⟨(1736,1753),[7]⟩,
  ⟨(1771,1781),[29]⟩,
  ⟨(1934,1948),[35]⟩,
  ⟨(1939,1951),[27]⟩,
  ⟨(1954,1969),[9]⟩,
  ⟨(1957,1974),[11]⟩,
  ⟨(1959,1972),[2]⟩,
  ⟨(1962,1977),[5]⟩,
  ⟨(1975,1988),[50]⟩,
  ⟨(1976,1989),[47]⟩,
  ⟨(1984,2004),[17]⟩,
  ⟨(1996,2010),[21]⟩,
  ⟨(2005,2020),[34]⟩,
  ⟨(2017,2030),[30]⟩,
  ⟨(2039,2057),[42]⟩,
  ⟨(2040,2058),[40]⟩,
  ⟨(2046,2060),[49]⟩,
  ⟨(2047,2061),[46]⟩,
  ⟨(2048,2062),[1]⟩,
  ⟨(2051,2067),[4]⟩,
  ⟨(2073,2094),[16]⟩,
  ⟨(2080,2097),[24]⟩,
  ⟨(2234,2251),[22]⟩,
  ⟨(2271,2289),[44]⟩,
  ⟨(2298,2318),[36]⟩,
  ⟨(2312,2326),[33]⟩,
  ⟨(2322,2342),[19]⟩,
  ⟨(2525,2541),[38]⟩,
  ⟨(2530,2544),[31]⟩,
  ⟨(2552,2571),[43]⟩,
  ⟨(2553,2572),[41]⟩,
  ⟨(2573,2593),[14]⟩,
  ⟨(2596,2613),[37]⟩,
  ⟨(2627,2645),[8]⟩,
  ⟨(2630,2650),[10]⟩,
  ⟨(2662,2683),[13]⟩,
  ⟨(2669,2686),[20]⟩,
  ⟨(2810,2832),[51]⟩,
  ⟨(2839,2863),[39]⟩,
  ⟨(2859,2881),[23]⟩,
  ⟨(2878,2901),[45]⟩,
  ⟨(2884,2907),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1447
