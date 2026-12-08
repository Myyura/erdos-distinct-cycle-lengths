module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1058
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(244, 245), (292, 293), (292, 293), (292, 293), (308, 300), (292, 291), (292, 293), (292, 293), (292, 287), (292, 293), (292, 293), (292, 293), (280, 277), (250, 249), (292, 293)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1122,1126),[28]⟩,
  ⟨(1131,1136),[12]⟩,
  ⟨(1163,1172),[3]⟩,
  ⟨(1164,1168),[0]⟩,
  ⟨(1168,1172),[6]⟩,
  ⟨(1405,1406),[25]⟩,
  ⟨(1412,1415),[26]⟩,
  ⟨(1692,1694),[15]⟩,
  ⟨(1699,1714),[32]⟩,
  ⟨(1710,1712),[29]⟩,
  ⟨(1717,1720),[18]⟩,
  ⟨(1750,1752),[7]⟩,
  ⟨(1942,1958),[4]⟩,
  ⟨(1950,1958),[5, 11]⟩,
  ⟨(1951,1954),[1]⟩,
  ⟨(1954,1959),[2, 9]⟩,
  ⟨(1983,1990),[16, 24]⟩,
  ⟨(1990,1991),[17]⟩,
  ⟨(1992,2000),[30]⟩,
  ⟨(1996,1997),[27, 35]⟩,
  ⟨(1996,2001),[34]⟩,
  ⟨(2014,2018),[21]⟩,
  ⟨(2029,2032),[50]⟩,
  ⟨(2032,2033),[42, 49]⟩,
  ⟨(2052,2060),[47]⟩,
  ⟨(2056,2060),[40, 46]⟩,
  ⟨(2230,2234),[44]⟩,
  ⟨(2276,2280),[22]⟩,
  ⟨(2289,2298),[33]⟩,
  ⟨(2294,2298),[36]⟩,
  ⟨(2295,2304),[19]⟩,
  ⟨(2528,2542),[10]⟩,
  ⟨(2537,2538),[8]⟩,
  ⟨(2574,2584),[31, 38]⟩,
  ⟨(2578,2584),[37]⟩,
  ⟨(2592,2602),[13, 20]⟩,
  ⟨(2600,2602),[14]⟩,
  ⟨(2615,2616),[43]⟩,
  ⟨(2638,2644),[41]⟩,
  ⟨(2816,2818),[51]⟩,
  ⟨(2818,2820),[45]⟩,
  ⟨(2843,2846),[48]⟩,
  ⟨(2858,2860),[23]⟩,
  ⟨(2875,2882),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1058
