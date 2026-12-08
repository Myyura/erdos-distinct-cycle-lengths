module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R627
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (280, 281), (265, 264), (280, 281), (280, 281), (262, 261), (280, 281), (292, 293), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1105,1107),[6]⟩,
  ⟨(1110,1112),[0]⟩,
  ⟨(1129,1131),[12]⟩,
  ⟨(1132,1136),[3, 28]⟩,
  ⟨(1406,1409),[26]⟩,
  ⟨(1408,1413),[25]⟩,
  ⟨(1655,1657),[7]⟩,
  ⟨(1680,1686),[32]⟩,
  ⟨(1682,1686),[29]⟩,
  ⟨(1701,1705),[15]⟩,
  ⟨(1704,1710),[18]⟩,
  ⟨(1927,1930),[16, 40]⟩,
  ⟨(1939,1942),[42]⟩,
  ⟨(1942,1947),[24, 46]⟩,
  ⟨(1951,1954),[34]⟩,
  ⟨(1953,1958),[17]⟩,
  ⟨(1954,1959),[49]⟩,
  ⟨(1966,1971),[4]⟩,
  ⟨(1968,1975),[47]⟩,
  ⟨(1977,1982),[11, 35]⟩,
  ⟨(1978,1983),[1, 30]⟩,
  ⟨(1980,1987),[21, 50]⟩,
  ⟨(1989,1994),[9]⟩,
  ⟨(1992,1999),[5, 27]⟩,
  ⟨(2004,2011),[2]⟩,
  ⟨(2227,2231),[36]⟩,
  ⟨(2230,2236),[33]⟩,
  ⟨(2249,2255),[44]⟩,
  ⟨(2254,2260),[19]⟩,
  ⟨(2276,2284),[22]⟩,
  ⟨(2499,2504),[13]⟩,
  ⟨(2511,2516),[10]⟩,
  ⟨(2513,2520),[41]⟩,
  ⟨(2514,2521),[20]⟩,
  ⟨(2523,2528),[8, 37]⟩,
  ⟨(2525,2532),[14, 43]⟩,
  ⟨(2549,2556),[38]⟩,
  ⟨(2564,2573),[31]⟩,
  ⟨(2775,2781),[39]⟩,
  ⟨(2799,2805),[45]⟩,
  ⟨(2824,2834),[51]⟩,
  ⟨(2826,2834),[23, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R627
