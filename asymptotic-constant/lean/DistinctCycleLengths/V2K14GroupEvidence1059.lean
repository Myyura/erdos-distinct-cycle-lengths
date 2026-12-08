module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1059
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(244, 245), (292, 293), (292, 293), (292, 293), (304, 291), (292, 293), (292, 293), (292, 293), (296, 285), (292, 293), (292, 293), (292, 293), (280, 281), (248, 249), (292, 293)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1120,1128),[28]⟩,
  ⟨(1122,1132),[12]⟩,
  ⟨(1158,1168),[3]⟩,
  ⟨(1164,1172),[0]⟩,
  ⟨(1168,1172),[6]⟩,
  ⟨(1404,1409),[25]⟩,
  ⟨(1412,1417),[26]⟩,
  ⟨(1692,1698),[15]⟩,
  ⟨(1692,1712),[32]⟩,
  ⟨(1708,1714),[29]⟩,
  ⟨(1708,1716),[18]⟩,
  ⟨(1750,1756),[7]⟩,
  ⟨(1937,1956),[4]⟩,
  ⟨(1945,1952),[5, 11]⟩,
  ⟨(1951,1956),[1]⟩,
  ⟨(1952,1959),[2, 9]⟩,
  ⟨(1987,1992),[16, 24]⟩,
  ⟨(1988,1995),[17]⟩,
  ⟨(1989,1996),[30]⟩,
  ⟨(1995,2000),[27, 35]⟩,
  ⟨(1996,2003),[34]⟩,
  ⟨(2005,2012),[21]⟩,
  ⟨(2031,2036),[50]⟩,
  ⟨(2032,2039),[42, 49]⟩,
  ⟨(2041,2060),[47]⟩,
  ⟨(2049,2056),[40, 46]⟩,
  ⟨(2232,2236),[44]⟩,
  ⟨(2276,2284),[22]⟩,
  ⟨(2286,2292),[33]⟩,
  ⟨(2286,2304),[19]⟩,
  ⟨(2292,2300),[36]⟩,
  ⟨(2523,2540),[10]⟩,
  ⟨(2537,2540),[8]⟩,
  ⟨(2567,2584),[31, 38]⟩,
  ⟨(2575,2580),[37]⟩,
  ⟨(2583,2600),[13, 20]⟩,
  ⟨(2591,2596),[14]⟩,
  ⟨(2617,2620),[43]⟩,
  ⟨(2627,2644),[41]⟩,
  ⟨(2816,2826),[45]⟩,
  ⟨(2818,2820),[51]⟩,
  ⟨(2836,2840),[48]⟩,
  ⟨(2862,2864),[23]⟩,
  ⟨(2872,2876),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1059
