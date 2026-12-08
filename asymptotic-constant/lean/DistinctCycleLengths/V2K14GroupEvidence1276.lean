module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1276
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(289, 286), (280, 282), (283, 282), (280, 282), (279, 281), (278, 281), (280, 282), (282, 282), (280, 282), (289, 286), (289, 286), (301, 298), (280, 282), (280, 282), (289, 286)]
def word : Nat → Nat := fun i => (masks0_131[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1135,1138),[29]⟩,
  ⟨(1135,1140),[14]⟩,
  ⟨(1136,1138),[28]⟩,
  ⟨(1148,1150),[13, 22]⟩,
  ⟨(1401,1409),[1, 3]⟩,
  ⟨(1698,1699),[0]⟩,
  ⟨(1698,1700),[21]⟩,
  ⟨(1699,1700),[42]⟩,
  ⟨(1710,1711),[41]⟩,
  ⟨(1711,1712),[6]⟩,
  ⟨(1975,1980),[2, 18, 31, 45]⟩,
  ⟨(1979,1981),[17, 19, 30, 32]⟩,
  ⟨(1982,1983),[4, 16, 33, 43]⟩,
  ⟨(1987,1992),[10, 39]⟩,
  ⟨(1991,1993),[9, 11, 23, 25]⟩,
  ⟨(1994,1995),[8, 37]⟩,
  ⟨(2258,2263),[47]⟩,
  ⟨(2260,2262),[15]⟩,
  ⟨(2260,2263),[5]⟩,
  ⟨(2270,2275),[12]⟩,
  ⟨(2272,2275),[36]⟩,
  ⟨(2553,2557),[44, 46]⟩,
  ⟨(2564,2565),[24, 49]⟩,
  ⟨(2565,2569),[38, 40, 48, 50]⟩,
  ⟨(2566,2573),[26, 51]⟩,
  ⟨(2818,2827),[20]⟩,
  ⟨(2820,2826),[34]⟩,
  ⟨(2820,2827),[35]⟩,
  ⟨(2832,2838),[7, 27]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1276
