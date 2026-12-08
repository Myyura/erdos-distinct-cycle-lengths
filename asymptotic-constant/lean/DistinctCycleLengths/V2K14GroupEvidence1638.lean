module
public import DistinctCycleLengths.V2RawBandGroups
public import DistinctCycleLengths.V2K14GroupWords0_02

@[expose] public section
namespace DistinctCycleLengths.V2K14Moving.GroupChecks.R1638
open RawBasis
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def weights : List (Nat × Nat) := [(202, 182), (363, 369), (365, 371), (352, 386), (351, 360), (200, 201), (357, 366), (365, 349), (197, 201)]
def word : Nat → Nat := fun i => (masks0_16[i]?).getD 0
def endpoints (i : Nat) := slots 1 weights (word i)

def part0 : List BandGroup := [
  ⟨(1068,1095),[1]⟩,
  ⟨(1085,1106),[3]⟩,
  ⟨(1114,1115),[0]⟩,
  ⟨(1117,1119),[13]⟩,
  ⟨(1117,1138),[6]⟩,
  ⟨(1457,1514),[11]⟩,
  ⟨(1461,1481),[8]⟩,
  ⟨(1470,1478),[4]⟩,
  ⟨(1476,1506),[10]⟩,
  ⟨(1481,1489),[2]⟩,
  ⟨(1490,1491),[9]⟩,
  ⟨(1828,1888),[7]⟩,
  ⟨(1829,1840),[12]⟩,
  ⟨(1836,1853),[5]⟩]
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

end DistinctCycleLengths.V2K14Moving.GroupChecks.R1638
