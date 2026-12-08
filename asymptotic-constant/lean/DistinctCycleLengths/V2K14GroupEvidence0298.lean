module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R298
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 271), (319, 319), (294, 295), (270, 271), (294, 295), (274, 273), (290, 289), (294, 295), (294, 295), (270, 271), (270, 271), (270, 271), (270, 271), (270, 271), (346, 350)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1128,1132),[3, 12, 28]⟩,
  ⟨(1173,1174),[6]⟩,
  ⟨(1204,1207),[0]⟩,
  ⟨(1403,1405),[26]⟩,
  ⟨(1426,1434),[25]⟩,
  ⟨(1668,1674),[15, 32]⟩,
  ⟨(1713,1716),[18]⟩,
  ⟨(1744,1749),[29]⟩,
  ⟨(1797,1803),[7]⟩,
  ⟨(1938,1941),[24, 34, 46, 49]⟩,
  ⟨(1991,1995),[1, 4, 16, 30, 40, 42]⟩,
  ⟨(2014,2024),[9, 11, 21, 35, 47, 50]⟩,
  ⟨(2059,2066),[2, 5, 17, 27]⟩,
  ⟨(2208,2216),[44]⟩,
  ⟨(2253,2258),[22]⟩,
  ⟨(2284,2291),[33]⟩,
  ⟨(2337,2345),[19, 36]⟩,
  ⟨(2526,2531),[8, 10, 20, 37]⟩,
  ⟨(2579,2585),[13]⟩,
  ⟨(2602,2614),[38]⟩,
  ⟨(2647,2656),[14, 31, 41, 43]⟩,
  ⟨(2793,2800),[51]⟩,
  ⟨(2824,2833),[45]⟩,
  ⟨(2877,2887),[23, 39, 48]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R298
