module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_07

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R80
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(311, 312), (311, 312), (319, 320), (242, 240), (311, 312), (311, 312), (311, 312), (311, 312), (311, 312), (311, 312), (311, 312), (311, 312)]
def word : Nat → Nat := fun i => (masks0_61[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1183,1184),[15]⟩,
  ⟨(1244,1248),[3, 6, 24]⟩,
  ⟨(1486,1488),[7, 10, 11, 16]⟩,
  ⟨(1563,1568),[0, 1, 4, 22]⟩,
  ⟨(1805,1808),[9, 19]⟩,
  ⟨(1866,1872),[2, 27]⟩,
  ⟨(2108,2112),[14, 17, 20, 21]⟩,
  ⟨(2185,2192),[5, 25, 26, 28]⟩,
  ⟨(2427,2432),[8, 12, 13, 18]⟩,
  ⟨(2488,2496),[23]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x1fffffff := by decide +kernel
theorem ends0 : part0.all (groupCheck 29 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x1fffffff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 29 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R80
