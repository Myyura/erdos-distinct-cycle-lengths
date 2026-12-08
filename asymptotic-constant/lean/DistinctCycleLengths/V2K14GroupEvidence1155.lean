module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1155
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(376, 366), (376, 366), (229, 204), (205, 228), (205, 228), (376, 378), (364, 354), (352, 366), (364, 366)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1098,1104),[1, 12]⟩,
  ⟨(1138,1200),[9]⟩,
  ⟨(1152,1174),[3]⟩,
  ⟨(1164,1174),[0]⟩,
  ⟨(1490,1542),[6]⟩,
  ⟨(1518,1526),[5]⟩,
  ⟨(1526,1530),[2]⟩,
  ⟨(1530,1550),[11]⟩,
  ⟨(1538,1566),[7]⟩,
  ⟨(1542,1550),[8]⟩,
  ⟨(1890,1908),[4]⟩,
  ⟨(1896,1902),[13]⟩,
  ⟨(1902,1908),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1155
