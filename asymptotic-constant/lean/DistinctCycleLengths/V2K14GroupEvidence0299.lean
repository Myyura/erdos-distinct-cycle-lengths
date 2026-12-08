module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R299
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 274), (269, 271), (294, 296), (269, 271), (294, 296), (350, 345), (294, 296), (294, 296), (300, 300), (269, 271), (313, 309), (269, 271), (269, 271), (302, 304), (269, 271)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1126,1134),[3, 6]⟩,
  ⟨(1165,1171),[28]⟩,
  ⟨(1171,1175),[12]⟩,
  ⟨(1212,1213),[0]⟩,
  ⟨(1422,1426),[25]⟩,
  ⟨(1427,1432),[26]⟩,
  ⟨(1703,1713),[32]⟩,
  ⟨(1709,1717),[15, 18]⟩,
  ⟨(1751,1754),[7]⟩,
  ⟨(1778,1783),[29]⟩,
  ⟨(1940,1954),[27, 35]⟩,
  ⟨(1967,1983),[2, 5, 9, 11]⟩,
  ⟨(1983,1989),[47, 50]⟩,
  ⟨(2010,2018),[17, 21]⟩,
  ⟨(2015,2024),[30, 34]⟩,
  ⟨(2054,2061),[1, 4]⟩,
  ⟨(2058,2059),[40, 42, 46, 49]⟩,
  ⟨(2096,2097),[16, 24]⟩,
  ⟨(2247,2259),[22]⟩,
  ⟨(2286,2296),[44]⟩,
  ⟨(2316,2325),[33, 36]⟩,
  ⟨(2334,2337),[19]⟩,
  ⟨(2528,2546),[31, 38]⟩,
  ⟨(2571,2581),[41, 43]⟩,
  ⟨(2598,2610),[14]⟩,
  ⟨(2603,2616),[37]⟩,
  ⟨(2642,2653),[8, 10]⟩,
  ⟨(2685,2688),[13, 20]⟩,
  ⟨(2824,2838),[51]⟩,
  ⟨(2854,2867),[39]⟩,
  ⟨(2872,2879),[23]⟩,
  ⟨(2899,2908),[45, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R299
