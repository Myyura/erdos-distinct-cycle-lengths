module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3066
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(138, 138), (146, 186), (344, 354), (368, 363), (323, 363), (315, 355), (289, 280), (269, 266), (282, 283), (275, 276)]
def word : Nat → Nat := fun i => (masks0_33[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(920,1001),[1]⟩,
  ⟨(981,983),[3]⟩,
  ⟨(1105,1115),[13]⟩,
  ⟨(1240,1321),[6]⟩,
  ⟨(1242,1318),[0]⟩,
  ⟨(1471,1540),[11]⟩,
  ⟨(1487,1575),[4]⟩,
  ⟨(1514,1596),[8]⟩,
  ⟨(1532,1609),[2]⟩,
  ⟨(1533,1596),[10]⟩,
  ⟨(1556,1558),[9]⟩,
  ⟨(1777,1866),[5]⟩,
  ⟨(1807,1871),[12]⟩,
  ⟨(1914,1991),[7]⟩]
theorem mark0 : marks (part0.flatMap BandGroup.indices) 0x0 = some 0x3fff := by decide +kernel
theorem ends0 : part0.all (groupCheck 14 endpoints) := by decide +kernel
theorem strict0 : part0.all (fun g => decide (g.ends.1 < g.ends.2)) := by decide +kernel

def groups : List BandGroup := part0
def tape : Nat := 0x3fff
theorem marked : marks (groups.flatMap BandGroup.indices) 0 = some tape := by
  unfold groups tape
  exact mark0
theorem endpoints_ok : groups.all (groupCheck 14 endpoints) := by
  simp [groups,ends0]
theorem strict : groups.all (fun g => decide (g.ends.1 < g.ends.2)) := by
  simp [groups,strict0]

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3066
