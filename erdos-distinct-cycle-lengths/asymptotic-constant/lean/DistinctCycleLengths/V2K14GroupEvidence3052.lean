module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_04

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R3052
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(242, 261), (352, 314), (290, 274), (302, 298), (301, 341), (278, 274), (340, 324), (288, 288), (32, 72), (325, 365)]
def word : Nat → Nat := fun i => (masks0_32[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(899,934),[7]⟩,
  ⟨(923,999),[6]⟩,
  ⟨(1121,1122),[3]⟩,
  ⟨(1253,1309),[9]⟩,
  ⟨(1268,1294),[0]⟩,
  ⟨(1469,1544),[2]⟩,
  ⟨(1498,1565),[8]⟩,
  ⟨(1498,1572),[11]⟩,
  ⟨(1507,1560),[1]⟩,
  ⟨(1541,1563),[5]⟩,
  ⟨(1556,1616),[12]⟩,
  ⟨(1771,1834),[13]⟩,
  ⟨(1810,1867),[4]⟩,
  ⟨(1919,1921),[10]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R3052
