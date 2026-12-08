module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R297
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(272, 273), (322, 322), (297, 297), (272, 273), (297, 297), (280, 279), (296, 296), (297, 297), (297, 297), (272, 273), (272, 273), (272, 273), (272, 273), (272, 273), (339, 342)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1138,1140),[3, 12, 28]⟩,
  ⟨(1187,1188),[6]⟩,
  ⟨(1212,1214),[0]⟩,
  ⟨(1418,1420),[26]⟩,
  ⟨(1427,1434),[25]⟩,
  ⟨(1682,1686),[15, 32]⟩,
  ⟨(1731,1734),[18]⟩,
  ⟨(1756,1760),[29]⟩,
  ⟨(1807,1810),[7]⟩,
  ⟨(1961,1964),[24, 34, 46, 49]⟩,
  ⟨(2012,2014),[1, 4, 16, 30, 40, 42]⟩,
  ⟨(2021,2028),[9, 11, 21, 35, 47, 50]⟩,
  ⟨(2070,2076),[2, 5, 17, 27]⟩,
  ⟨(2226,2232),[44]⟩,
  ⟨(2275,2280),[22]⟩,
  ⟨(2300,2306),[33]⟩,
  ⟨(2351,2356),[19, 36]⟩,
  ⟨(2555,2558),[8, 10, 20, 37]⟩,
  ⟨(2606,2608),[13]⟩,
  ⟨(2615,2622),[38]⟩,
  ⟨(2664,2670),[14, 31, 41, 43]⟩,
  ⟨(2819,2826),[51]⟩,
  ⟨(2844,2852),[45]⟩,
  ⟨(2895,2902),[23, 39, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R297
