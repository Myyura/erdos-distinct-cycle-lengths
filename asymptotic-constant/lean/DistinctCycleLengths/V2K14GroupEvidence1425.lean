module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1425
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(190, 187), (371, 377), (366, 367), (356, 357), (366, 367), (371, 372), (214, 211), (352, 353), (214, 216)]
def word : Nat → Nat := fun i => (masks0_22[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1089,1097),[1]⟩,
  ⟨(1093,1096),[7]⟩,
  ⟨(1126,1127),[0]⟩,
  ⟨(1141,1142),[3]⟩,
  ⟨(1151,1152),[13]⟩,
  ⟨(1483,1490),[2]⟩,
  ⟨(1485,1488),[5]⟩,
  ⟨(1502,1504),[6, 10]⟩,
  ⟨(1507,1509),[8]⟩,
  ⟨(1536,1543),[11]⟩,
  ⟨(1847,1849),[12]⟩,
  ⟨(1864,1872),[9]⟩,
  ⟨(1887,1895),[4]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1425
