module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1173
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(329, 330), (252, 282), (278, 300), (305, 282), (269, 294), (263, 262), (305, 282), (298, 294), (315, 316), (257, 258), (293, 270), (281, 282), (281, 282), (257, 282), (301, 290)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1146),[6]⟩,
  ⟨(1127,1150),[28]⟩,
  ⟨(1150,1184),[0]⟩,
  ⟨(1152,1153),[3]⟩,
  ⟨(1169,1194),[12]⟩,
  ⟨(1406,1413),[25]⟩,
  ⟨(1406,1414),[26]⟩,
  ⟨(1668,1681),[29]⟩,
  ⟨(1684,1714),[32]⟩,
  ⟨(1690,1732),[7]⟩,
  ⟨(1729,1740),[18]⟩,
  ⟨(1758,1784),[15]⟩,
  ⟨(1917,1948),[40]⟩,
  ⟨(1922,1948),[42]⟩,
  ⟨(1930,1973),[46]⟩,
  ⟨(1930,1978),[49]⟩,
  ⟨(1939,1994),[16]⟩,
  ⟨(1949,2002),[30]⟩,
  ⟨(1966,2048),[4]⟩,
  ⟨(1967,1988),[17]⟩,
  ⟨(1976,1995),[24]⟩,
  ⟨(1992,2021),[47]⟩,
  ⟨(1992,2026),[50]⟩,
  ⟨(1994,2004),[21]⟩,
  ⟨(1994,2042),[5]⟩,
  ⟨(1996,2018),[34]⟩,
  ⟨(1996,2060),[11]⟩,
  ⟨(2019,2048),[1]⟩,
  ⟨(2040,2064),[27]⟩,
  ⟨(2042,2047),[2]⟩,
  ⟨(2049,2060),[9]⟩,
  ⟨(2058,2066),[35]⟩,
  ⟨(2187,2250),[36]⟩,
  ⟨(2232,2238),[33]⟩,
  ⟨(2303,2326),[19]⟩,
  ⟨(2304,2344),[22]⟩,
  ⟨(2315,2320),[44]⟩,
  ⟨(2530,2582),[13]⟩,
  ⟨(2558,2576),[14]⟩,
  ⟨(2561,2584),[37]⟩,
  ⟨(2564,2586),[20]⟩,
  ⟨(2574,2575),[41]⟩,
  ⟨(2574,2580),[43]⟩,
  ⟨(2578,2630),[10]⟩,
  ⟨(2607,2628),[31]⟩,
  ⟨(2609,2646),[38]⟩,
  ⟨(2630,2631),[8]⟩,
  ⟨(2744,2814),[39]⟩,
  ⟨(2800,2844),[48]⟩,
  ⟨(2838,2869),[45]⟩,
  ⟨(2866,2875),[51]⟩,
  ⟨(2890,2918),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1173
