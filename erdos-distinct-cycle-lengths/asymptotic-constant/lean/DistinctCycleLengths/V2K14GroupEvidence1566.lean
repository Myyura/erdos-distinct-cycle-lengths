module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1566
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 271), (269, 267), (292, 297), (274, 269), (286, 297), (348, 347), (297, 293), (294, 300), (306, 295), (268, 272), (311, 307), (273, 265), (267, 271), (307, 299), (273, 269)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1121,1137),[3]⟩,
  ⟨(1122,1131),[6]⟩,
  ⟨(1158,1172),[12]⟩,
  ⟨(1166,1175),[28]⟩,
  ⟨(1204,1224),[0]⟩,
  ⟨(1411,1431),[25]⟩,
  ⟨(1426,1428),[26]⟩,
  ⟨(1700,1705),[18]⟩,
  ⟨(1703,1708),[32]⟩,
  ⟨(1707,1715),[15]⟩,
  ⟨(1740,1761),[7]⟩,
  ⟨(1780,1787),[29]⟩,
  ⟨(1936,1956),[27]⟩,
  ⟨(1938,1955),[35]⟩,
  ⟨(1967,1968),[5]⟩,
  ⟨(1967,1969),[11]⟩,
  ⟨(1968,1983),[2]⟩,
  ⟨(1970,1982),[9]⟩,
  ⟨(1974,1991),[47]⟩,
  ⟨(1979,1992),[50]⟩,
  ⟨(2001,2025),[30]⟩,
  ⟨(2003,2016),[17]⟩,
  ⟨(2006,2018),[21]⟩,
  ⟨(2014,2021),[34]⟩,
  ⟨(2047,2052),[4]⟩,
  ⟨(2048,2056),[40]⟩,
  ⟨(2048,2067),[1]⟩,
  ⟨(2049,2061),[42]⟩,
  ⟨(2050,2057),[46]⟩,
  ⟨(2055,2058),[49]⟩,
  ⟨(2077,2109),[24]⟩,
  ⟨(2083,2100),[16]⟩,
  ⟨(2243,2254),[22]⟩,
  ⟨(2281,2294),[44]⟩,
  ⟨(2316,2324),[36]⟩,
  ⟨(2317,2320),[33]⟩,
  ⟨(2318,2335),[19]⟩,
  ⟨(2528,2537),[38]⟩,
  ⟨(2529,2535),[31]⟩,
  ⟨(2566,2576),[41]⟩,
  ⟨(2571,2577),[43]⟩,
  ⟨(2594,2613),[37]⟩,
  ⟨(2598,2603),[14]⟩,
  ⟨(2635,2645),[10]⟩,
  ⟨(2636,2660),[8]⟩,
  ⟨(2672,2696),[20]⟩,
  ⟨(2678,2687),[13]⟩,
  ⟨(2809,2841),[51]⟩,
  ⟨(2853,2857),[39]⟩,
  ⟨(2861,2884),[23]⟩,
  ⟨(2894,2898),[48]⟩,
  ⟨(2895,2906),[45]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1566
