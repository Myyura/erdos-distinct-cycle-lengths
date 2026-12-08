module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3061
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(280, 262), (48, 60), (289, 272), (306, 305), (315, 327), (258, 271), (324, 384), (321, 363), (289, 286), (324, 336)]
def word : Nat → Nat := fun i => (masks0_35[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(903,1018),[11]⟩,
  ⟨(958,963),[0]⟩,
  ⟨(1134,1142),[1]⟩,
  ⟨(1249,1312),[6]⟩,
  ⟨(1256,1305),[7]⟩,
  ⟨(1487,1488),[2]⟩,
  ⟨(1510,1604),[10]⟩,
  ⟨(1511,1555),[3]⟩,
  ⟨(1529,1610),[12]⟩,
  ⟨(1558,1624),[8]⟩,
  ⟨(1559,1603),[5]⟩,
  ⟨(1813,1874),[4]⟩,
  ⟨(1820,1895),[9]⟩,
  ⟨(1875,1963),[13]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3061
