module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R304
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(270, 270), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283), (282, 283)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1116,1119),[12]⟩,
  ⟨(1128,1132),[0, 3, 6, 28]⟩,
  ⟨(1398,1402),[26]⟩,
  ⟨(1410,1415),[25]⟩,
  ⟨(1680,1685),[15, 18]⟩,
  ⟨(1692,1698),[7, 29, 32]⟩,
  ⟨(1962,1968),[1, 2, 4, 5, 9, 11, 27, 30, 34, 35]⟩,
  ⟨(1974,1981),[16, 17, 21, 24, 40, 42, 46, 47, 49, 50]⟩,
  ⟨(2244,2251),[19, 22, 44]⟩,
  ⟨(2256,2264),[33, 36]⟩,
  ⟨(2526,2534),[8, 10, 31, 37, 38]⟩,
  ⟨(2538,2547),[13, 14, 20, 41, 43]⟩,
  ⟨(2808,2817),[23, 45, 48, 51]⟩,
  ⟨(2820,2830),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R304
