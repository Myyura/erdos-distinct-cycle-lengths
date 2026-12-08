module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1559
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(215, 228), (337, 339), (345, 333), (346, 333), (341, 338), (221, 218), (342, 338), (338, 340), (222, 212)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1010,1024),[3]⟩,
  ⟨(1011,1025),[1]⟩,
  ⟨(1108,1123),[13]⟩,
  ⟨(1111,1123),[0]⟩,
  ⟨(1118,1119),[6]⟩,
  ⟨(1439,1472),[11]⟩,
  ⟨(1442,1463),[9]⟩,
  ⟨(1446,1466),[2]⟩,
  ⟨(1450,1469),[10]⟩,
  ⟨(1452,1463),[8]⟩,
  ⟨(1455,1457),[4]⟩,
  ⟨(1773,1812),[7]⟩,
  ⟨(1790,1800),[5]⟩,
  ⟨(1795,1802),[12]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1559
