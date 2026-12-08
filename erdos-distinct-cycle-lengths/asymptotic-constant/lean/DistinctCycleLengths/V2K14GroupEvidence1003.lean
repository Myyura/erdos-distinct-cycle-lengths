module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1003
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(304, 305), (280, 281), (278, 278), (256, 257), (285, 276), (287, 287), (304, 305), (352, 353), (256, 257), (280, 281), (280, 281), (280, 281), (280, 286), (280, 281), (288, 289)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1135,1138),[0]⟩,
  ⟨(1140,1147),[12]⟩,
  ⟨(1142,1145),[6]⟩,
  ⟨(1168,1172),[28]⟩,
  ⟨(1172,1173),[3]⟩,
  ⟨(1407,1411),[26]⟩,
  ⟨(1408,1418),[25]⟩,
  ⟨(1637,1638),[32]⟩,
  ⟨(1669,1673),[7]⟩,
  ⟨(1729,1733),[18]⟩,
  ⟨(1750,1760),[15]⟩,
  ⟨(1791,1796),[29]⟩,
  ⟨(1922,1925),[47]⟩,
  ⟨(1941,1946),[40]⟩,
  ⟨(1941,1951),[16]⟩,
  ⟨(1942,1948),[35]⟩,
  ⟨(1967,1978),[24]⟩,
  ⟨(1968,1972),[46]⟩,
  ⟨(1968,1975),[27]⟩,
  ⟨(1972,1973),[4]⟩,
  ⟨(1989,1994),[34]⟩,
  ⟨(1990,2001),[17]⟩,
  ⟨(1995,1996),[11]⟩,
  ⟨(2015,2021),[1]⟩,
  ⟨(2016,2028),[50]⟩,
  ⟨(2018,2021),[21]⟩,
  ⟨(2021,2023),[5]⟩,
  ⟨(2037,2047),[42]⟩,
  ⟨(2038,2044),[9]⟩,
  ⟨(2063,2074),[49]⟩,
  ⟨(2064,2071),[2]⟩,
  ⟨(2068,2069),[30]⟩,
  ⟨(2214,2226),[44]⟩,
  ⟨(2257,2260),[19]⟩,
  ⟨(2260,2262),[33]⟩,
  ⟨(2325,2331),[36]⟩,
  ⟨(2336,2349),[22]⟩,
  ⟨(2505,2507),[41]⟩,
  ⟨(2551,2554),[13]⟩,
  ⟨(2554,2556),[10]⟩,
  ⟨(2578,2580),[20]⟩,
  ⟨(2597,2604),[8]⟩,
  ⟨(2598,2611),[43]⟩,
  ⟨(2601,2603),[14]⟩,
  ⟨(2603,2606),[38]⟩,
  ⟨(2629,2633),[31]⟩,
  ⟨(2650,2652),[37]⟩,
  ⟨(2794,2797),[39]⟩,
  ⟨(2800,2815),[51]⟩,
  ⟨(2837,2850),[45]⟩,
  ⟨(2863,2877),[23]⟩,
  ⟨(2915,2916),[48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1003
