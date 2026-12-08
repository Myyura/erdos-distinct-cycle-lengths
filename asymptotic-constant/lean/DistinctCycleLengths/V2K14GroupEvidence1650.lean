module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1650
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(225, 210), (368, 386), (330, 374), (360, 360), (371, 355), (180, 187), (368, 355), (366, 371), (220, 191)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1066,1115),[3]⟩,
  ⟨(1086,1097),[1]⟩,
  ⟨(1104,1134),[13]⟩,
  ⟨(1130,1146),[0]⟩,
  ⟨(1133,1143),[6]⟩,
  ⟨(1448,1499),[11]⟩,
  ⟨(1463,1486),[10]⟩,
  ⟨(1464,1509),[9]⟩,
  ⟨(1497,1552),[4]⟩,
  ⟨(1501,1506),[2]⟩,
  ⟨(1509,1510),[8]⟩,
  ⟨(1829,1853),[7]⟩,
  ⟨(1840,1852),[12]⟩,
  ⟨(1873,1907),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1650
