module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1366
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(222, 217), (367, 385), (343, 361), (367, 361), (367, 361), (186, 181), (367, 361), (367, 373), (210, 205)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1077,1107),[3]⟩,
  ⟨(1095,1101),[1]⟩,
  ⟨(1120,1130),[13]⟩,
  ⟨(1142,1144),[0, 6]⟩,
  ⟨(1469,1497),[11]⟩,
  ⟨(1473,1505),[9]⟩,
  ⟨(1481,1485),[10]⟩,
  ⟨(1509,1517),[2, 8]⟩,
  ⟨(1529,1533),[4]⟩,
  ⟨(1840,1854),[7]⟩,
  ⟨(1852,1854),[12]⟩,
  ⟨(1900,1902),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1366
