module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1424
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(190, 187), (371, 377), (366, 367), (371, 372), (356, 357), (214, 211), (352, 353), (366, 367), (214, 216)]
def word : Nat → Nat := fun i => (masks0_19[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1089,1097),[3]⟩,
  ⟨(1093,1096),[1]⟩,
  ⟨(1131,1132),[6]⟩,
  ⟨(1141,1142),[0]⟩,
  ⟨(1146,1147),[13]⟩,
  ⟨(1475,1478),[10]⟩,
  ⟨(1492,1494),[2]⟩,
  ⟨(1498,1505),[4]⟩,
  ⟨(1507,1509),[11]⟩,
  ⟨(1512,1514),[8]⟩,
  ⟨(1531,1538),[9]⟩,
  ⟨(1849,1857),[5]⟩,
  ⟨(1857,1859),[12]⟩,
  ⟨(1892,1900),[7]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1424
