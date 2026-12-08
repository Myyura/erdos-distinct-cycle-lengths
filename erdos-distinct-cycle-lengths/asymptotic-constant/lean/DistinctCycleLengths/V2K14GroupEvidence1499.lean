module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1499
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(219, 200), (365, 362), (365, 358), (368, 356), (353, 367), (212, 208), (356, 363), (356, 371), (201, 214)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1077,1094),[1]⟩,
  ⟨(1083,1086),[3]⟩,
  ⟨(1125,1156),[13]⟩,
  ⟨(1126,1164),[6]⟩,
  ⟨(1138,1139),[0]⟩,
  ⟨(1485,1520),[10]⟩,
  ⟨(1490,1508),[11]⟩,
  ⟨(1494,1506),[4]⟩,
  ⟨(1499,1509),[2]⟩,
  ⟨(1499,1513),[9]⟩,
  ⟨(1505,1508),[8]⟩,
  ⟨(1861,1867),[12]⟩,
  ⟨(1864,1865),[7]⟩,
  ⟨(1865,1866),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1499
