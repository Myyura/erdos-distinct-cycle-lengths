module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R975
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(344, 316), (284, 280), (284, 277), (284, 280), (284, 280), (244, 262), (296, 292), (284, 304), (332, 328), (260, 280), (284, 280), (260, 280), (272, 268), (308, 280), (292, 288)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1129),[6]⟩,
  ⟨(1124,1132),[3]⟩,
  ⟨(1153,1196),[12]⟩,
  ⟨(1164,1170),[0]⟩,
  ⟨(1184,1192),[28]⟩,
  ⟨(1396,1416),[25]⟩,
  ⟨(1416,1418),[26]⟩,
  ⟨(1684,1706),[29]⟩,
  ⟨(1696,1715),[7]⟩,
  ⟨(1716,1740),[32]⟩,
  ⟨(1725,1752),[15]⟩,
  ⟨(1728,1752),[18]⟩,
  ⟨(1900,1966),[49]⟩,
  ⟨(1912,1951),[42]⟩,
  ⟨(1912,1954),[46]⟩,
  ⟨(1924,1939),[40]⟩,
  ⟨(1965,2020),[17]⟩,
  ⟨(1972,1987),[34]⟩,
  ⟨(1972,1990),[30]⟩,
  ⟨(1975,2008),[16]⟩,
  ⟨(1984,2028),[50]⟩,
  ⟨(1989,2044),[11]⟩,
  ⟨(1990,1996),[24]⟩,
  ⟨(1992,1996),[21]⟩,
  ⟨(1996,2016),[47]⟩,
  ⟨(2004,2080),[5]⟩,
  ⟨(2014,2068),[4]⟩,
  ⟨(2025,2056),[9]⟩,
  ⟨(2040,2092),[2]⟩,
  ⟨(2049,2056),[35]⟩,
  ⟨(2050,2080),[1]⟩,
  ⟨(2064,2092),[27]⟩,
  ⟨(2216,2251),[36]⟩,
  ⟨(2230,2240),[33]⟩,
  ⟨(2300,2308),[22]⟩,
  ⟨(2309,2368),[44]⟩,
  ⟨(2314,2324),[19]⟩,
  ⟨(2528,2559),[37]⟩,
  ⟨(2561,2600),[14]⟩,
  ⟨(2571,2588),[13]⟩,
  ⟨(2576,2586),[20]⟩,
  ⟨(2583,2624),[10]⟩,
  ⟨(2585,2600),[41]⟩,
  ⟨(2588,2597),[43]⟩,
  ⟨(2612,2621),[38]⟩,
  ⟨(2619,2636),[8]⟩,
  ⟨(2636,2648),[31]⟩,
  ⟨(2772,2775),[39]⟩,
  ⟨(2823,2868),[45]⟩,
  ⟨(2844,2850),[48]⟩,
  ⟨(2880,2886),[23]⟩,
  ⟨(2884,2924),[51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R975
