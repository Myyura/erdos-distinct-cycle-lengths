module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1141
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(389, 367), (341, 367), (203, 222), (239, 186), (215, 210), (389, 391), (365, 367), (365, 367), (341, 343)]
def word : Nat → Nat := fun i => (masks0_26[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1095,1101),[1, 12]⟩,
  ⟨(1118,1172),[0]⟩,
  ⟨(1124,1166),[3]⟩,
  ⟨(1154,1208),[9]⟩,
  ⟨(1473,1525),[6]⟩,
  ⟨(1485,1489),[2]⟩,
  ⟨(1489,1533),[8]⟩,
  ⟨(1521,1573),[7]⟩,
  ⟨(1533,1537),[5]⟩,
  ⟨(1533,1585),[11]⟩,
  ⟨(1840,1890),[4]⟩,
  ⟨(1900,1902),[10, 13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1141
