module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R824
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 273), (321, 321), (297, 297), (272, 273), (297, 297), (279, 279), (295, 295), (297, 297), (297, 297), (272, 273), (272, 273), (272, 273), (272, 273), (272, 273), (342, 344)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1138,1140),[3, 12, 28]⟩,
  ⟨(1185,1186),[6]⟩,
  ⟨(1213,1215),[0]⟩,
  ⟨(1416,1419),[26]⟩,
  ⟨(1430,1436),[25]⟩,
  ⟨(1682,1686),[15, 32]⟩,
  ⟨(1729,1732),[18]⟩,
  ⟨(1757,1761),[29]⟩,
  ⟨(1808,1811),[7]⟩,
  ⟨(1959,1963),[24, 34, 46, 49]⟩,
  ⟨(2010,2013),[1, 4, 16, 30, 40, 42]⟩,
  ⟨(2024,2030),[9, 11, 21, 35, 47, 50]⟩,
  ⟨(2071,2076),[2, 5, 17, 27]⟩,
  ⟨(2226,2232),[44]⟩,
  ⟨(2273,2278),[22]⟩,
  ⟨(2301,2307),[33]⟩,
  ⟨(2352,2357),[19, 36]⟩,
  ⟨(2553,2557),[8, 10, 20, 37]⟩,
  ⟨(2604,2607),[13]⟩,
  ⟨(2618,2624),[38]⟩,
  ⟨(2665,2670),[14, 31, 41, 43]⟩,
  ⟨(2817,2824),[51]⟩,
  ⟨(2845,2853),[45]⟩,
  ⟨(2896,2903),[23, 39, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R824
