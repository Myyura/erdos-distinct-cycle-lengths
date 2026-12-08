module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R987
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(282, 287), (273, 277), (296, 301), (273, 277), (296, 301), (311, 316), (332, 289), (296, 301), (267, 272), (273, 253), (304, 260), (249, 277), (285, 289), (304, 309), (273, 277)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1135,1140),[28]⟩,
  ⟨(1144,1150),[6]⟩,
  ⟨(1149,1178),[12]⟩,
  ⟨(1150,1168),[3]⟩,
  ⟨(1154,1183),[0]⟩,
  ⟨(1410,1412),[26]⟩,
  ⟨(1412,1415),[25]⟩,
  ⟨(1669,1720),[7]⟩,
  ⟨(1691,1736),[18]⟩,
  ⟨(1698,1701),[32]⟩,
  ⟨(1715,1736),[15]⟩,
  ⟨(1745,1789),[29]⟩,
  ⟨(1913,1944),[35]⟩,
  ⟨(1917,1935),[47]⟩,
  ⟨(1929,1947),[50]⟩,
  ⟨(1932,1973),[27]⟩,
  ⟨(1973,2029),[9]⟩,
  ⟨(1973,2038),[46]⟩,
  ⟨(1985,2026),[40]⟩,
  ⟨(1985,2041),[11]⟩,
  ⟨(1985,2050),[49]⟩,
  ⟨(1995,2002),[21]⟩,
  ⟨(1997,2038),[42]⟩,
  ⟨(2000,2016),[34]⟩,
  ⟨(2002,2067),[17]⟩,
  ⟨(2006,2039),[1]⟩,
  ⟨(2012,2052),[24]⟩,
  ⟨(2016,2024),[30]⟩,
  ⟨(2017,2033),[2]⟩,
  ⟨(2018,2051),[4]⟩,
  ⟨(2024,2040),[16]⟩,
  ⟨(2029,2045),[5]⟩,
  ⟨(2248,2284),[44]⟩,
  ⟨(2255,2267),[19]⟩,
  ⟨(2257,2294),[22]⟩,
  ⟨(2275,2311),[36]⟩,
  ⟨(2311,2347),[33]⟩,
  ⟨(2507,2587),[41]⟩,
  ⟨(2517,2558),[38]⟩,
  ⟨(2519,2599),[43]⟩,
  ⟨(2546,2577),[31]⟩,
  ⟨(2592,2647),[14]⟩,
  ⟨(2602,2632),[20]⟩,
  ⟨(2610,2629),[8]⟩,
  ⟨(2614,2620),[13, 37]⟩,
  ⟨(2622,2641),[10]⟩,
  ⟨(2790,2842),[51]⟩,
  ⟨(2813,2833),[23]⟩,
  ⟨(2833,2877),[39]⟩,
  ⟨(2858,2861),[48]⟩,
  ⟨(2858,2933),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R987
