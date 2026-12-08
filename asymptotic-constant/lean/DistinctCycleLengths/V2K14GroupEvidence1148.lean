module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_01

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1148
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(213, 213), (351, 356), (353, 349), (354, 354), (358, 354), (354, 354), (213, 213), (208, 213), (353, 349)]
def word : Nat → Nat := fun i => (masks0_15[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1057,1065),[0]⟩,
  ⟨(1058,1059),[7]⟩,
  ⟨(1128,1129),[1, 13]⟩,
  ⟨(1135,1136),[3]⟩,
  ⟨(1478,1480),[6]⟩,
  ⟨(1478,1485),[2]⟩,
  ⟨(1480,1490),[8]⟩,
  ⟨(1483,1491),[10]⟩,
  ⟨(1484,1485),[4]⟩,
  ⟨(1487,1488),[12]⟩,
  ⟨(1832,1840),[11]⟩,
  ⟨(1837,1839),[5, 9]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1148
