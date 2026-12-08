module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R305
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (287, 287), (281, 282), (281, 282), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1124,1128),[0, 3, 6, 28]⟩,
  ⟨(1130,1133),[12]⟩,
  ⟨(1405,1410),[26]⟩,
  ⟨(1411,1415),[25]⟩,
  ⟨(1686,1692),[7, 29, 32]⟩,
  ⟨(1692,1697),[15, 18]⟩,
  ⟨(1967,1974),[1, 2, 4, 5, 9, 11, 27, 30, 34, 35]⟩,
  ⟨(1973,1979),[16, 17, 21, 24, 40, 42, 46, 47, 49, 50]⟩,
  ⟨(2248,2256),[33, 36]⟩,
  ⟨(2254,2261),[19, 22, 44]⟩,
  ⟨(2529,2538),[8, 10, 31, 37, 38]⟩,
  ⟨(2535,2543),[13, 14, 20, 41, 43]⟩,
  ⟨(2810,2820),[39]⟩,
  ⟨(2816,2825),[23, 45, 48, 51]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R305
