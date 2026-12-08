module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1088
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(312, 300), (275, 276), (286, 334), (275, 276), (275, 276), (287, 275), (299, 252), (287, 287), (275, 324), (275, 276), (239, 300), (275, 276), (275, 276), (335, 276), (283, 284)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1115),[3]⟩,
  ⟨(1112,1210),[12]⟩,
  ⟨(1135,1138),[6]⟩,
  ⟨(1135,1144),[0]⟩,
  ⟨(1163,1172),[28]⟩,
  ⟨(1403,1424),[26]⟩,
  ⟨(1407,1412),[25]⟩,
  ⟨(1650,1766),[29]⟩,
  ⟨(1674,1773),[15]⟩,
  ⟨(1675,1680),[18]⟩,
  ⟨(1681,1769),[7]⟩,
  ⟨(1704,1710),[32]⟩,
  ⟨(1897,2012),[47]⟩,
  ⟨(1909,2023),[50]⟩,
  ⟨(1912,2013),[40]⟩,
  ⟨(1924,2024),[42]⟩,
  ⟨(1925,1931),[46]⟩,
  ⟨(1937,1942),[49]⟩,
  ⟨(1940,2054),[5]⟩,
  ⟨(1951,2066),[2]⟩,
  ⟨(1966,1986),[30]⟩,
  ⟨(1969,1975),[21]⟩,
  ⟨(1972,2061),[16]⟩,
  ⟨(1979,1985),[24]⟩,
  ⟨(1981,2070),[35]⟩,
  ⟨(1988,1994),[27]⟩,
  ⟨(1989,2009),[34]⟩,
  ⟨(1992,1998),[17]⟩,
  ⟨(2003,2034),[4]⟩,
  ⟨(2014,2046),[1]⟩,
  ⟨(2022,2041),[11]⟩,
  ⟨(2033,2053),[9]⟩,
  ⟨(2191,2304),[33]⟩,
  ⟨(2221,2311),[19]⟩,
  ⟨(2237,2243),[22]⟩,
  ⟨(2272,2362),[44]⟩,
  ⟨(2284,2303),[36]⟩,
  ⟨(2482,2598),[41]⟩,
  ⟨(2494,2609),[43]⟩,
  ⟨(2534,2624),[13]⟩,
  ⟨(2542,2547),[20]⟩,
  ⟨(2543,2633),[38]⟩,
  ⟨(2551,2556),[31]⟩,
  ⟨(2552,2571),[37]⟩,
  ⟨(2554,2561),[14]⟩,
  ⟨(2589,2619),[10]⟩,
  ⟨(2600,2631),[8]⟩,
  ⟨(2783,2874),[23]⟩,
  ⟨(2825,2841),[39]⟩,
  ⟨(2826,2843),[48]⟩,
  ⟨(2832,2835),[51]⟩,
  ⟨(2849,2866),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1088
