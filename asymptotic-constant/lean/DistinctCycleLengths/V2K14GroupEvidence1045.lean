module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1045
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 330), (276, 282), (290, 288), (305, 282), (245, 270), (263, 262), (281, 306), (298, 294), (315, 316), (257, 258), (281, 282), (281, 282), (281, 282), (281, 282), (289, 290)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1129),[3]⟩,
  ⟨(1128,1158),[6]⟩,
  ⟨(1145,1170),[12]⟩,
  ⟨(1148,1174),[0]⟩,
  ⟨(1150,1151),[28]⟩,
  ⟨(1413,1418),[25]⟩,
  ⟨(1414,1430),[26]⟩,
  ⟨(1669,1692),[29]⟩,
  ⟨(1684,1690),[32]⟩,
  ⟨(1693,1752),[18]⟩,
  ⟨(1714,1720),[7]⟩,
  ⟨(1758,1784),[15]⟩,
  ⟨(1913,1942),[46]⟩,
  ⟨(1917,1924),[40]⟩,
  ⟨(1942,1966),[49]⟩,
  ⟨(1946,1948),[42]⟩,
  ⟨(1949,1978),[30]⟩,
  ⟨(1973,1980),[47]⟩,
  ⟨(1979,2012),[17]⟩,
  ⟨(1980,1982),[21]⟩,
  ⟨(1982,2042),[5]⟩,
  ⟨(1983,2012),[24]⟩,
  ⟨(1987,1994),[16]⟩,
  ⟨(1990,2024),[4]⟩,
  ⟨(1996,2024),[11]⟩,
  ⟨(2002,2004),[50]⟩,
  ⟨(2006,2008),[34]⟩,
  ⟨(2046,2066),[35]⟩,
  ⟨(2048,2067),[1]⟩,
  ⟨(2048,2073),[9]⟩,
  ⟨(2052,2064),[27]⟩,
  ⟨(2059,2066),[2]⟩,
  ⟨(2202,2232),[33]⟩,
  ⟨(2235,2238),[36]⟩,
  ⟨(2279,2314),[19]⟩,
  ⟨(2320,2339),[44]⟩,
  ⟨(2332,2340),[22]⟩,
  ⟨(2525,2572),[37]⟩,
  ⟨(2539,2574),[41]⟩,
  ⟨(2546,2576),[14]⟩,
  ⟨(2550,2576),[20]⟩,
  ⟨(2554,2558),[13]⟩,
  ⟨(2566,2618),[10]⟩,
  ⟨(2568,2598),[43]⟩,
  ⟨(2571,2628),[31]⟩,
  ⟨(2585,2610),[38]⟩,
  ⟨(2642,2643),[8]⟩,
  ⟨(2768,2778),[39]⟩,
  ⟨(2800,2832),[48]⟩,
  ⟨(2857,2862),[45]⟩,
  ⟨(2887,2902),[51]⟩,
  ⟨(2902,2918),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1045
