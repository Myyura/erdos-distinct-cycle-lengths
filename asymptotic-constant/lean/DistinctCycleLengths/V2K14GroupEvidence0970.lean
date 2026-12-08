module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_16

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R970
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(294, 291), (288, 290), (240, 242), (288, 290), (288, 290), (288, 290), (240, 242), (288, 290), (288, 290), (294, 291), (294, 291), (288, 290), (288, 290), (294, 291), (342, 339)]
def word : Nat → Nat := fun i => (masks0_128[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1162,1164),[0, 2, 28, 29, 43]⟩,
  ⟨(1638,1645),[3, 9, 18, 32]⟩,
  ⟨(1644,1646),[1]⟩,
  ⟨(1734,1741),[4, 5, 7, 8, 22, 36]⟩,
  ⟨(1740,1742),[15, 27, 30, 42]⟩,
  ⟨(2220,2226),[26, 31]⟩,
  ⟨(2226,2227),[24, 38, 44, 50]⟩,
  ⟨(2316,2322),[13, 16, 41]⟩,
  ⟨(2322,2323),[6, 10, 19, 20, 21, 23, 25, 33, 34, 35, 37, 39, 45, 46, 48, 49]⟩,
  ⟨(2784,2804),[11]⟩,
  ⟨(2796,2806),[17, 40, 52]⟩,
  ⟨(2892,2902),[12, 14]⟩,
  ⟨(2905,2910),[47, 51]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffffffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 53 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffffffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 53 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R970
