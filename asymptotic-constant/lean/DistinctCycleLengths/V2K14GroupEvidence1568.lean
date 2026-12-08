module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1568
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 277), (293, 288), (279, 287), (277, 277), (287, 278), (291, 292), (295, 284), (290, 296), (299, 294), (291, 291), (280, 280), (290, 274), (285, 289), (284, 278), (286, 284)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1118,1122),[12]⟩,
  ⟨(1133,1157),[6]⟩,
  ⟨(1139,1140),[3]⟩,
  ⟨(1154,1171),[0]⟩,
  ⟨(1159,1164),[28]⟩,
  ⟨(1405,1425),[25]⟩,
  ⟨(1424,1425),[26]⟩,
  ⟨(1681,1717),[18]⟩,
  ⟨(1683,1706),[15]⟩,
  ⟨(1707,1723),[32]⟩,
  ⟨(1719,1738),[7]⟩,
  ⟨(1725,1737),[29]⟩,
  ⟨(1967,1983),[11]⟩,
  ⟨(1967,1994),[21]⟩,
  ⟨(1973,1978),[9]⟩,
  ⟨(1976,2011),[46]⟩,
  ⟨(1978,2002),[5]⟩,
  ⟨(1978,2010),[47]⟩,
  ⟨(1982,1995),[34]⟩,
  ⟨(1984,1994),[35]⟩,
  ⟨(1984,1997),[2]⟩,
  ⟨(1990,2002),[17]⟩,
  ⟨(1991,2024),[24]⟩,
  ⟨(1993,1998),[40]⟩,
  ⟨(1995,2013),[27]⟩,
  ⟨(1996,2011),[4]⟩,
  ⟨(2002,2006),[1]⟩,
  ⟨(2006,2022),[49]⟩,
  ⟨(2008,2011),[16]⟩,
  ⟨(2008,2021),[50]⟩,
  ⟨(2009,2011),[30]⟩,
  ⟨(2009,2023),[42]⟩,
  ⟨(2265,2282),[22]⟩,
  ⟨(2267,2273),[44]⟩,
  ⟨(2267,2298),[19]⟩,
  ⟨(2273,2296),[33]⟩,
  ⟨(2290,2304),[36]⟩,
  ⟨(2552,2571),[14]⟩,
  ⟨(2553,2582),[10]⟩,
  ⟨(2553,2593),[20]⟩,
  ⟨(2559,2577),[8]⟩,
  ⟨(2563,2587),[41]⟩,
  ⟨(2568,2580),[37]⟩,
  ⟨(2570,2579),[38]⟩,
  ⟨(2570,2580),[13]⟩,
  ⟨(2581,2598),[31]⟩,
  ⟨(2593,2598),[43]⟩,
  ⟨(2832,2866),[51]⟩,
  ⟨(2838,2863),[39]⟩,
  ⟨(2838,2864),[48]⟩,
  ⟨(2839,2840),[45]⟩,
  ⟨(2851,2863),[23]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1568
