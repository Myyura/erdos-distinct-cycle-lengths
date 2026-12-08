module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_03

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1143
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(365, 360), (204, 201), (389, 384), (204, 213), (329, 360), (365, 360), (401, 384), (341, 360), (240, 213)]
def word : Nat → Nat := fun i => (masks0_25[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1095,1104),[1, 11]⟩,
  ⟨(1134,1138),[7]⟩,
  ⟨(1158,1162),[0]⟩,
  ⟨(1170,1186),[6]⟩,
  ⟨(1479,1494),[2]⟩,
  ⟨(1479,1506),[10]⟩,
  ⟨(1503,1518),[3, 9]⟩,
  ⟨(1542,1599),[12]⟩,
  ⟨(1554,1599),[4]⟩,
  ⟨(1868,1902),[5]⟩,
  ⟨(1878,1916),[13]⟩,
  ⟨(1890,1892),[8]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1143
