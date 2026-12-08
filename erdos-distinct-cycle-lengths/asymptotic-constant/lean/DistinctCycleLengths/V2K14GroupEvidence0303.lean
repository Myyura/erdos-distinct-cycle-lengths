module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_14

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R303
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(269, 269), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282), (281, 282)]
def word : Nat → Nat := fun i => (masks0_119[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1112,1115),[12]⟩,
  ⟨(1124,1128),[0, 3, 6, 28]⟩,
  ⟨(1393,1397),[26]⟩,
  ⟨(1405,1410),[25]⟩,
  ⟨(1674,1679),[15, 18]⟩,
  ⟨(1686,1692),[7, 29, 32]⟩,
  ⟨(1955,1961),[1, 2, 4, 5, 9, 11, 27, 30, 34, 35]⟩,
  ⟨(1967,1974),[16, 17, 21, 24, 40, 42, 46, 47, 49, 50]⟩,
  ⟨(2236,2243),[19, 22, 44]⟩,
  ⟨(2248,2256),[33, 36]⟩,
  ⟨(2517,2525),[8, 10, 31, 37, 38]⟩,
  ⟨(2529,2538),[13, 14, 20, 41, 43]⟩,
  ⟨(2798,2807),[23, 45, 48, 51]⟩,
  ⟨(2810,2820),[39]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R303
