module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1016
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 273), (317, 323), (293, 298), (317, 273), (293, 298), (274, 278), (265, 270), (293, 298), (293, 298), (269, 273), (269, 273), (269, 273), (269, 273), (269, 273), (342, 348)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1142),[12, 28]⟩,
  ⟨(1142,1172),[3]⟩,
  ⟨(1144,1164),[6]⟩,
  ⟨(1174,1194),[0]⟩,
  ⟨(1418,1440),[25]⟩,
  ⟨(1420,1446),[26]⟩,
  ⟨(1682,1710),[18]⟩,
  ⟨(1688,1710),[15, 32]⟩,
  ⟨(1712,1740),[29]⟩,
  ⟨(1788,1818),[7]⟩,
  ⟨(1908,1938),[24, 49]⟩,
  ⟨(1938,1956),[34, 46]⟩,
  ⟨(1984,2016),[4, 16, 30, 42]⟩,
  ⟨(2004,2036),[11, 50]⟩,
  ⟨(2016,2032),[1, 40]⟩,
  ⟨(2024,2058),[5, 17]⟩,
  ⟨(2036,2052),[9, 21, 35, 47]⟩,
  ⟨(2058,2072),[2, 27]⟩,
  ⟨(2234,2248),[44]⟩,
  ⟨(2256,2268),[22]⟩,
  ⟨(2286,2298),[33]⟩,
  ⟨(2326,2364),[19, 36]⟩,
  ⟨(2494,2534),[10, 37]⟩,
  ⟨(2534,2542),[8, 20]⟩,
  ⟨(2590,2632),[38]⟩,
  ⟨(2610,2654),[31, 43]⟩,
  ⟨(2612,2618),[13]⟩,
  ⟨(2654,2658),[14, 41]⟩,
  ⟨(2802,2806),[51]⟩,
  ⟨(2832,2836),[45]⟩,
  ⟨(2864,2910),[48]⟩,
  ⟨(2910,2912),[23, 39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1016
